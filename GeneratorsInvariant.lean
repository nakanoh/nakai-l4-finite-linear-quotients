module

public import GeneratorsSpan
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Ring.GeomSum

/-! Averaging finite linear combinations of monomial functions of bidegree (*,0)
or (*,1) under the binary dihedral group. -/

@[expose] public section
namespace Nakai.Dic

noncomputable section

/-- Points in the plane paired with covectors. -/
abbrev Phase := (ℂ × ℂ) × (ℂ × ℂ)
abbrev Observable := Phase → ℂ

def X : Observable := fun p => p.1.1
def Y : Observable := fun p => p.1.2
def U : Observable := fun p => p.2.1
def V : Observable := fun p => p.2.2

/-- Polynomial functions independent of the covector. -/
def scalars : Submodule ℂ Observable :=
  Submodule.span ℂ {r | ∃ a b : ℕ, r = X^a*Y^b}

/-- Symbols linear in the covector with polynomial coefficients. -/
def symbols : Submodule ℂ Observable :=
  Submodule.span ℂ {r | ∃ a b : ℕ, r = X^a*Y^b*U ∨ r = X^a*Y^b*V}

/-- Invariance under simultaneous point and dual substitutions. -/
def invariant (ζ : ℂˣ) (r : Observable) : Prop :=
  ∀ g ∈ group ζ, ∀ p : Phase, r (g p.1, dual g p.2) = r p

def diagonal (w : ℂˣ) (p : Phase) : Phase := (sigma w p.1, sigma (w⁻¹) p.2)
def swap (p : Phase) : Phase := (tau p.1, tau p.2)

/-- The unnormalized Reynolds sum, written with the two normal forms of the group. -/
def orbitSum (k : ℕ) (ζ : ℂˣ) (r : Observable) : Observable := fun p =>
  ∑ i ∈ Finset.range (2*k), (r (diagonal (ζ^i) p) + r (diagonal (ζ^i) (swap p)))

variable {k : ℕ} {ζ : ℂˣ}

theorem orbitSum_invariant (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (r : Observable) (hr : invariant ζ r) : orbitSum k ζ r = (↑(4*k:ℕ):ℂ) • r := by
  funext p
  unfold orbitSum
  have he (i : ℕ) (hi : i ∈ Finset.range (2*k)) :
      r (diagonal (ζ^i) p) + r (diagonal (ζ^i) (swap p)) = r p + r p := by
    let j : Fin (2*k) := ⟨i,Finset.mem_range.mp hi⟩
    have hd := hr (sigma (ζ^i)) ((group_normal k hk ζ hζ _).mpr ⟨j,Or.inl rfl⟩) p
    have ha := hr (sigma (ζ^i)*tau) ((group_normal k hk ζ hζ _).mpr ⟨j,Or.inr rfl⟩) p
    rw [dual_sigma] at hd
    rw [dual_anti, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at ha
    exact congrArg₂ (· + ·) hd ha
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem weight_zero (hζ : orderOf ζ = 2*k) (a b : ℕ) (h : ¬ a ≡ b [MOD 2*k]) :
    ∑ i ∈ Finset.range (2*k), ((↑(ζ^a * (ζ^b)⁻¹) : ℂ)^i) = 0 := by
  have hu : (↑(ζ^a * (ζ^b)⁻¹) : ℂ) ≠ 1 := by
    intro he
    apply h
    rw [← hζ, ← pow_eq_pow_iff_modEq (x := ζ)]
    exact mul_inv_eq_one.mp (Units.ext he)
  have hp (m : ℕ) : (ζ^m)^(2*k) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← hζ, pow_orderOf_eq_one, one_pow]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hu)
  rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, mul_pow, inv_pow, hp, hp, inv_one,
    one_mul, Units.val_one, sub_self]

private theorem orbitSum_eigen (hζ : orderOf ζ = 2*k)
    (M : Submodule (base k X Y) Observable) (r : Observable) (a b : ℕ)
    (eigen : ∀ (w : ℂˣ) (p : Phase),
      r (diagonal w p) = (↑w:ℂ)^a * (↑(w⁻¹):ℂ)^b * r p)
    (pair : a ≡ b [MOD 2*k] → (r + r ∘ swap) ∈ M) :
    orbitSum k ζ r ∈ M := by
  have he : orbitSum k ζ r =
      (∑ i ∈ Finset.range (2*k), ((↑(ζ^a * (ζ^b)⁻¹) : ℂ)^i)) • (r + r ∘ swap) := by
    funext p
    rw [orbitSum, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.add_apply, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [eigen, eigen, ← mul_add, ← Units.val_pow_eq_pow_val (ζ^a * (ζ^b)⁻¹) i, mul_pow, inv_pow,
      ← pow_mul ζ a i, ← pow_mul ζ b i, Nat.mul_comm a, Nat.mul_comm b,
      pow_mul ζ i a, pow_mul ζ i b, ← inv_pow (ζ^i) b, Units.val_mul,
      Units.val_pow_eq_pow_val (ζ^i) a, Units.val_pow_eq_pow_val ((ζ^i)⁻¹) b]
  rw [he]
  by_cases h : a ≡ b [MOD 2*k]
  · exact M.smul_of_tower_mem _ (pair h)
  · rw [weight_zero hζ a b h, zero_smul]; exact M.zero_mem

private theorem span_orbit (hk : 0 < k) (hζ : orderOf ζ = 2*k)
    {S : Set Observable} (M : Submodule (base k X Y) Observable)
    (mono : ∀ r ∈ S, orbitSum k ζ r ∈ M) (r : Observable)
    (hp : r ∈ Submodule.span ℂ S) (hr : invariant ζ r) : r ∈ M := by
  apply (M.smul_mem_iff (Nat.cast_ne_zero.mpr (show 4*k ≠ 0 by omega) :
    (↑(4*k:ℕ):ℂ) ≠ 0)).mp
  rw [← orbitSum_invariant k hk ζ hζ r hr]
  clear hr
  induction hp using Submodule.span_induction with
  | mem x hx => exact mono x hx
  | zero =>
    rw [show orbitSum k ζ 0 = 0 by funext p; simp [orbitSum]]
    exact M.zero_mem
  | add x y _ _ hx hy =>
    have he : orbitSum k ζ (x+y) = orbitSum k ζ x + orbitSum k ζ y := by
      funext p
      rw [Pi.add_apply, orbitSum, orbitSum, orbitSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.add_apply, Pi.add_apply]
      ring
    rw [he]; exact M.add_mem hx hy
  | smul a x _ hx =>
    have he : orbitSum k ζ (a • x) = a • orbitSum k ζ x := by
      funext p
      simp only [orbitSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
    rw [he]; exact M.smul_of_tower_mem a hx

/-- Every invariant polynomial function of the point has the form A(f,g)+hB(f,g). -/
theorem invariant_scalars (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (r : Observable) (hp : r ∈ scalars) (hr : invariant ζ r) :
    r ∈ Submodule.span (base k X Y) ({1, X*Y*(X^(2*k)-Y^(2*k))} : Set Observable) := by
  unfold scalars at hp
  refine span_orbit hk hζ _ ?_ r hp hr
  rintro s ⟨a,b,rfl⟩
  apply orbitSum_eigen hζ _ _ a b
  · intro w p
    simp only [Pi.mul_apply, Pi.pow_apply, diagonal, X, Y, sigma, Equiv.coe_fn_mk, mul_pow]
    ring
  · intro hab
    rw [show (X^a*Y^b) ∘ swap = Y^a*(-X)^b by rfl]
    exact scalar_pairs k a b hab X Y

/-- The transposed monomial yields the same pair up to the parity sign. -/
private theorem swap_v (a b : ℕ) (hab : b ≡ a+1 [MOD 2*k]) :
    X^a*Y^b*V + (X^a*Y^b*V) ∘ swap =
      ((-1:ℂ)^a) • (X^b*Y^a*U + Y^b*(-X)^a*V) := by
  have hpar := hab.of_dvd (show 2 ∣ 2*k from dvd_mul_right 2 k)
  have hs : (-1:ℂ)^b = -((-1:ℂ)^a) := by
    have hmod (n : ℕ) : (-1:ℂ)^n = (-1:ℂ)^(n%2) := by
      conv => lhs; rw [← Nat.mod_add_div n 2, pow_add, pow_mul, neg_sq, one_pow, one_pow,
        mul_one]
    rw [hmod b, show b%2 = (a+1)%2 from hpar, ← hmod (a+1), pow_succ, mul_neg, mul_one]
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply,
    Pi.pow_apply, Pi.neg_apply, swap, X, Y, U, V, tau, Equiv.coe_fn_mk]
  rw [neg_pow p.1.1 b, neg_pow p.1.1 a]
  have hsign : (-1:ℂ)^a * (-1:ℂ)^a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_sq, one_pow, one_pow]
  rw [hs]
  linear_combination -(p.1.1^a * p.1.2^b * p.2.2) * hsign

/-- Every invariant linear symbol with polynomial coefficients lies in the module
over the parameter algebra generated by e, p, q and z. -/
theorem invariant_symbols (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (r : Observable) (hp : r ∈ symbols) (hr : invariant ζ r) :
    let t := forms k X Y U V
    r ∈ Submodule.span (base k X Y) ({t.e,t.p,t.q,t.z} : Set Observable) := by
  unfold symbols at hp
  let t := forms k X Y U V
  let M := Submodule.span (base k X Y) ({t.e,t.p,t.q,t.z} : Set Observable)
  refine span_orbit hk hζ M ?_ r hp hr
  rintro s ⟨a,b,rfl | rfl⟩
  · apply orbitSum_eigen hζ _ _ a (b+1)
    · intro w p
      simp only [Pi.mul_apply, Pi.pow_apply, diagonal, X, Y, U, sigma, Equiv.coe_fn_mk, mul_pow]
      ring
    · intro hab
      rw [show (X^a*Y^b*U) ∘ swap = Y^a*(-X)^b*V by rfl]
      exact field_pairs k hk a b hab X Y U V
  · apply orbitSum_eigen hζ _ _ (a+1) b
    · intro w p
      simp only [Pi.mul_apply, Pi.pow_apply, diagonal, X, Y, V, sigma, Equiv.coe_fn_mk, inv_inv,
        mul_pow]
      ring
    · intro hab
      rw [swap_v a b hab.symm]
      exact M.smul_of_tower_mem _ (field_pairs k hk b a hab.symm X Y U V)

private theorem scalar_mul_le : scalars * scalars ≤ scalars := by
  unfold scalars
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a,b,rfl⟩, _, ⟨c,d,rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨a+c,b+d,by ring⟩

private theorem symbol_mul_le : scalars * symbols ≤ symbols := by
  unfold scalars symbols
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a,b,rfl⟩, _, ⟨c,d,rfl | rfl⟩, rfl⟩
  · exact Submodule.subset_span ⟨a+c,b+d,Or.inl (by ring)⟩
  · exact Submodule.subset_span ⟨a+c,b+d,Or.inr (by ring)⟩

private theorem unit_s : 1 ∈ scalars := Submodule.subset_span ⟨0,0,by simp⟩
private theorem xy_s (a b : ℕ) : X^a*Y^b ∈ scalars := Submodule.subset_span ⟨a,b,rfl⟩
private theorem x_s (a : ℕ) : X^a ∈ scalars := by simpa using xy_s a 0
private theorem y_s (b : ℕ) : Y^b ∈ scalars := by simpa using xy_s 0 b
private theorem const_s (c : ℂ) : algebraMap ℂ Observable c ∈ scalars := by
  simpa only [Algebra.smul_def, mul_one] using scalars.smul_mem c unit_s

private theorem base_invariant (hk : 0 < k) (hζ : orderOf ζ = 2*k)
    {r : Observable} (hr : r ∈ base k X Y) : r ∈ scalars ∧ invariant ζ r := by
  unfold base at hr
  induction hr using Algebra.adjoin_induction with
  | mem s hs =>
    rcases Set.mem_insert_iff.mp hs with rfl | hs
    · refine ⟨scalars.add_mem (x_s _) (y_s _), ?_⟩
      intro g hg p
      exact congrArg Seven.f (forms_invariant k hk ζ hζ g hg p.1 p.2)
    · rw [Set.mem_singleton_iff.mp hs]
      refine ⟨xy_s _ _, ?_⟩
      intro g hg p
      exact congrArg Seven.g (forms_invariant k hk ζ hζ g hg p.1 p.2)
  | algebraMap c => exact ⟨const_s c, fun _ _ _ => rfl⟩
  | add a b _ _ ha hb =>
    exact ⟨scalars.add_mem ha.1 hb.1, fun g hg p => congrArg₂ (· + ·) (ha.2 g hg p) (hb.2 g hg p)⟩
  | mul a b _ _ ha hb =>
    exact ⟨scalar_mul_le (Submodule.mul_mem_mul ha.1 hb.1),
      fun g hg p => congrArg₂ (· * ·) (ha.2 g hg p) (hb.2 g hg p)⟩

private theorem span_invariant (hk : 0 < k) (hζ : orderOf ζ = 2*k)
    (M : Submodule ℂ Observable) (hm : scalars * M ≤ M) {S : Set Observable}
    (hs : ∀ x ∈ S, x ∈ M ∧ invariant ζ x)
    {r : Observable} (hr : r ∈ Submodule.span (base k X Y) S) : r ∈ M ∧ invariant ζ r := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact ⟨M.zero_mem, fun _ _ _ => rfl⟩
  | add x y _ _ hx hy =>
    exact ⟨M.add_mem hx.1 hy.1, fun g hg p => congrArg₂ (· + ·) (hx.2 g hg p) (hy.2 g hg p)⟩
  | smul c x _ hx =>
    have hc := base_invariant hk hζ c.property
    exact ⟨hm (Submodule.mul_mem_mul hc.1 hx.1),
      fun g hg p => congrArg₂ (· * ·) (hc.2 g hg p) (hx.2 g hg p)⟩

/-- Exact description of the invariant scalar polynomial functions. -/
theorem invariant_scalars_iff (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (r : Observable) :
    (r ∈ scalars ∧ invariant ζ r) ↔
    r ∈ Submodule.span (base k X Y) ({1, X*Y*(X^(2*k)-Y^(2*k))} : Set Observable) := by
  refine ⟨fun h => invariant_scalars k hk ζ hζ r h.1 h.2,
    fun h => span_invariant hk hζ scalars scalar_mul_le ?_ h⟩
  intro s hs
  rcases Set.mem_insert_iff.mp hs with rfl | hs
  · exact ⟨unit_s, fun _ _ _ => rfl⟩
  · rw [Set.mem_singleton_iff.mp hs]
    have hxy : X*Y ∈ scalars := by simpa using xy_s 1 1
    refine ⟨scalar_mul_le (Submodule.mul_mem_mul hxy (scalars.sub_mem (x_s _) (y_s _))), ?_⟩
    intro g hg p
    exact congrArg Seven.h (forms_invariant k hk ζ hζ g hg p.1 p.2)

/-- Exact description of all invariant polynomial symbols of dual degree one. -/
theorem invariant_symbols_iff (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (r : Observable) :
    let t := forms k X Y U V
    (r ∈ symbols ∧ invariant ζ r) ↔
      r ∈ Submodule.span (base k X Y) ({t.e,t.p,t.q,t.z} : Set Observable) := by
  refine ⟨fun h => invariant_symbols k hk ζ hζ r h.1 h.2,
    fun h => span_invariant hk hζ symbols symbol_mul_le ?_ h⟩
  have hx : X ∈ scalars := by simpa using x_s 1
  have hy : Y ∈ scalars := by simpa using y_s 1
  have hu : U ∈ symbols := Submodule.subset_span ⟨0,0,Or.inl (by simp)⟩
  have hv : V ∈ symbols := Submodule.subset_span ⟨0,0,Or.inr (by simp)⟩
  have mulS {a b : Observable} (ha : a ∈ scalars) (hb : b ∈ symbols) :=
    symbol_mul_le (Submodule.mul_mem_mul ha hb)
  have mulP {a b : Observable} (ha : a ∈ scalars) (hb : b ∈ scalars) :=
    scalar_mul_le (Submodule.mul_mem_mul ha hb)
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · refine ⟨symbols.add_mem (mulS hx hu) (mulS hy hv), ?_⟩
    intro g hg p
    exact congrArg Seven.e (forms_invariant k hk ζ hζ g hg p.1 p.2)
  · refine ⟨symbols.sub_mem (mulS (y_s _) hu) (mulS (x_s _) hv), ?_⟩
    intro g hg p
    exact congrArg Seven.p (forms_invariant k hk ζ hζ g hg p.1 p.2)
  · refine ⟨symbols.sub_mem (mulS (mulP (x_s _) hy) hu) (mulS (mulP hx (y_s _)) hv), ?_⟩
    intro g hg p
    exact congrArg Seven.q (forms_invariant k hk ζ hζ g hg p.1 p.2)
  · have hc : 2*(k:Observable)+1 ∈ scalars := by
      simpa only [map_add, map_mul, map_ofNat, map_natCast, map_one] using const_s (2*k+1)
    refine ⟨symbols.sub_mem (mulS (mulP hx (scalars.sub_mem (x_s _) (mulP hc (y_s _)))) hu)
      (mulS (mulP hy (scalars.sub_mem (mulP hc (x_s _)) (y_s _))) hv), ?_⟩
    intro g hg p
    exact congrArg Seven.z (forms_invariant k hk ζ hζ g hg p.1 p.2)

/-- The algebra generated by invariant scalar functions and invariant linear symbols. -/
def symbolAlgebra (ζ : ℂˣ) : Subalgebra ℂ Observable :=
  Algebra.adjoin ℂ {r | (r ∈ scalars ∨ r ∈ symbols) ∧ invariant ζ r}

private theorem span_to_algebra {P : Subalgebra ℂ Observable} (hp : base k X Y ≤ P)
    {S : Set Observable} (hs : ∀ s ∈ S, s ∈ P)
    {r : Observable} (hr : r ∈ Submodule.span (base k X Y) S) : r ∈ P := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact P.zero_mem
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | smul c x _ hx => exact P.mul_mem (hp c.property) hx

/-- The seven generators suffice for the entire product algebra of invariant
symbols of dual degrees zero and one. -/
theorem symbolAlgebra_eq_generated (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    symbolAlgebra ζ = generated (forms k X Y U V) := by
  let t := forms k X Y U V
  have hf : t.f ∈ base k X Y := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hg : t.g ∈ base k X Y :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hb : base k X Y ≤ generated t := by
    apply Algebra.adjoin_le
    intro r hr
    change r ∈ ({t.f,t.g} : Set Observable) at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> exact Algebra.subset_adjoin (by simp)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro r ⟨hp | hp, hi⟩
    · have hs := invariant_scalars k hk ζ hζ r hp hi
      refine span_to_algebra hb ?_ hs
      intro s hs
      change s ∈ ({1,t.h} : Set Observable) at hs
      rcases Set.mem_insert_iff.mp hs with rfl | hs
      · exact (generated t).one_mem
      · rw [Set.mem_singleton_iff.mp hs]; exact Algebra.subset_adjoin (by simp)
    · have hs := invariant_symbols k hk ζ hζ r hp hi
      refine span_to_algebra hb ?_ hs
      intro s hs
      change s ∈ ({t.e,t.p,t.q,t.z} : Set Observable) at hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> exact Algebra.subset_adjoin (by simp)
  · apply Algebra.adjoin_le
    intro r hr
    change r ∈ ({t.z,t.h,t.p,t.q,t.e,t.g,t.f} : Set Observable) at hr
    have hc (x : Observable) (h : x ∈ scalars ∧ invariant ζ x) : x ∈ symbolAlgebra ζ :=
      Algebra.subset_adjoin ⟨Or.inl h.1, h.2⟩
    have hl (x : Observable) (h : x ∈ ({t.e,t.p,t.q,t.z} : Set Observable)) :
        x ∈ symbolAlgebra ζ := by
      have hi := (invariant_symbols_iff k hk ζ hζ x).mpr (Submodule.subset_span h)
      exact Algebra.subset_adjoin ⟨Or.inr hi.1, hi.2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hl _ (by simp)
    · exact hc _ ((invariant_scalars_iff k hk ζ hζ _).mpr
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · exact hl _ (by simp)
    · exact hl _ (by simp)
    · exact hl _ (by simp)
    · exact hc _ (base_invariant hk hζ hg)
    · exact hc _ (base_invariant hk hζ hf)

/-- The standard monomials (10) span the actual product algebra of invariant
scalar functions and invariant linear symbols for every positive k. -/
theorem symbolAlgebra_span (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    (symbolAlgebra ζ).toSubmodule = Submodule.span ℂ (standard (forms k X Y U V)) := by
  rw [symbolAlgebra_eq_generated k hk ζ hζ]
  exact span_standard_forms k hk X Y U V

/-- All elements of the product algebra are invariant, in arbitrary dual degree. -/
theorem invariant_of_mem_symbolAlgebra (ζ : ℂˣ) (r : Observable)
    (hr : r ∈ symbolAlgebra ζ) : invariant ζ r := by
  unfold symbolAlgebra at hr
  induction hr using Algebra.adjoin_induction with
  | mem s hs => exact hs.2
  | algebraMap c => exact fun _ _ _ => rfl
  | add a b _ _ ha hb => exact fun g hg p => congrArg₂ (· + ·) (ha g hg p) (hb g hg p)
  | mul a b _ _ ha hb => exact fun g hg p => congrArg₂ (· * ·) (ha g hg p) (hb g hg p)

/-- Each coefficient function in the parameter algebra is symmetric. -/
private theorem base_symmetric {r : Observable} (hr : r ∈ base k X Y) (p : Phase) :
    r ((p.1.2, p.1.1), p.2) = r p := by
  unfold base at hr
  induction hr using Algebra.adjoin_induction with
  | mem s hs =>
    rcases Set.mem_insert_iff.mp hs with rfl | hs
    · exact add_comm _ _
    · rw [Set.mem_singleton_iff.mp hs]
      exact mul_comm _ _
  | algebraMap c => rfl
  | add a b _ _ ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b _ _ ha hb => exact congrArg₂ (· * ·) ha hb

/-- The two summands A and hB are unique as functions. This asserts uniqueness
of A, hence of the whole product hB, without a cancellation hypothesis on h. -/
theorem scalar_components (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (r : Observable) (hp : r ∈ scalars) (hr : invariant ζ r) :
    ∃! A : base k X Y, ∃ B : base k X Y, r = A.val + X*Y*(X^(2*k)-Y^(2*k))*B.val := by
  let H := X*Y*(X^(2*k)-Y^(2*k))
  have hex : ∃ A B : base k X Y, r = A.val + H*B.val := by
    have hs := invariant_scalars k hk ζ hζ r hp hr
    clear hp hr
    induction hs using Submodule.span_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨1,0,by simp⟩
      · rw [Set.mem_singleton_iff.mp hx]
        exact ⟨0,1,by simp [H]⟩
    | zero => exact ⟨0,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A,B,rfl⟩ := hx
      obtain ⟨C,D,rfl⟩ := hy
      refine ⟨A+C,B+D,?_⟩
      change A.val + H*B.val + (C.val + H*D.val) = A.val+C.val + H*(B.val+D.val)
      ring
    | smul c x _ hx =>
      obtain ⟨A,B,rfl⟩ := hx
      refine ⟨c*A,c*B,?_⟩
      change c.val*(A.val + H*B.val) = c.val*A.val + H*(c.val*B.val)
      ring
  obtain ⟨A,B,hAB⟩ := hex
  refine ⟨A,⟨B,hAB⟩,?_⟩
  rintro C ⟨D,hCD⟩
  apply Subtype.ext
  funext p
  let p' : Phase := ((p.1.2,p.1.1),p.2)
  have hh : H p' = -(H p) := by
    simp only [H, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, X, Y, p']
    ring
  have he : C.val + H*D.val = A.val + H*B.val := hCD.symm.trans hAB
  have h1 := congrFun he p
  have h2 := congrFun he p'
  simp only [Pi.add_apply, Pi.mul_apply] at h1 h2
  rw [hh, base_symmetric A.property p, base_symmetric B.property p,
      base_symmetric C.property p, base_symmetric D.property p] at h2
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 from two_ne_zero)
  linear_combination h1 + h2

end
end Nakai.Dic
