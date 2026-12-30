module
public import Rigidity
public import RigiditySymbols

/-!
# From generation of symbols to a scalar commutant
An equivariant endomorphism of the span of powers of linear forms acts on
the second variable of the evaluation kernel. At a degree without a gap,
the resulting kernel must be a scalar multiple of the original one.
-/

@[expose] public section
namespace Nakai.Rigidity
noncomputable section
open Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem Bihomogeneous.bilinear [FiniteDimensional k V] {F : Dual k V → V → k}
    (h : Bihomogeneous 1 1 F) : ∃ T : End k V, ∀ x y, F x y = x (T y) := by
  induction h with
  | pure hf hg =>
    obtain ⟨p, hp⟩ := linear_of_degree_one hf
    obtain ⟨q, hq⟩ := linear_of_degree_one hg
    obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective p
    exact ⟨q.smulRight v, fun x y => by
      simp only [hp, hq, evalEquiv_apply, Dual.eval_apply, LinearMap.smulRight_apply,
        map_smul, smul_eq_mul, mul_comm]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A, hA⟩ := h₁
    obtain ⟨B, hB⟩ := h₂
    exact ⟨A + B, fun x y => by simp only [hA, hB, LinearMap.add_apply, map_add]⟩

variable {G : Type*} [Group G] (ρ : Representation k G V)

theorem schur_bilinear [FiniteDimensional k V] [IsAlgClosed k] [ρ.IsIrreducible]
    {F} (h : Bihomogeneous 1 1 F) (hi : InvariantSymbol ρ F) :
    ∃ c : k, ∀ x y, F x y = c * x y := by
  obtain ⟨T, ht⟩ := h.bilinear
  have hcomm (g : G) (v : V) : T (ρ g v) = ρ g (T v) := by
    apply (evalEquiv k V).injective
    ext x
    have he := hi g (ρ.dual g⁻¹ x) v
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
      ht, ht, Representation.dual_apply, inv_inv] at he
    exact he
  let u := T.intertwiningMap_of_isIntertwiningMap ρ ρ hcomm
  obtain ⟨c, hc⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 u
  have he (y : V) : c • y = T y := congrArg (fun p : ρ.IntertwiningMap ρ => p y) hc
  exact ⟨c, fun x y => by rw [ht, ← he, map_smul, smul_eq_mul]⟩

/-- Only the evaluation pairing survives on the diagonal among products of
invariant vector fields for irreducible representations of dimension at least two. -/
theorem generated_diagonal [Fintype G] [CharZero k] [FiniteDimensional k V]
    [IsAlgClosed k] [ρ.IsIrreducible] (hr : 2 ≤ finrank k V)
    {a j F} (h : Generated ρ a j F) (he : a = j) :
    ∃ c : k, ∀ x y, F x y = c * x y ^ j := by
  have hm := no_linear_of_no_fixed ρ (fun _ => fixed_eq_zero ρ hr)
  induction h with
  | zero => exact ⟨0, fun _ _ => (zero_mul _).symm⟩
  | @basic a j F hj hF hI =>
    subst a
    rcases Nat.eq_zero_or_pos j with h₀ | h₁
    · subst j
      exact ⟨F 0 0, fun x y => by simpa using (hF.scale 0 0 x y).symm⟩
    · obtain rfl : j = 1 := by omega
      simpa only [pow_one] using schur_bilinear ρ hF hI
  | add _ _ h₁ h₂ =>
    obtain ⟨c, hc⟩ := h₁ he
    obtain ⟨d, hd⟩ := h₂ he
    exact ⟨c + d, fun x y => by simp only [hc, hd, add_mul]⟩
  | @mul a b j l F H hf hh h₁ h₂ =>
    by_cases hj : a < j
    · exact ⟨0, fun x y => by simp only [generated_vanish ρ hm hf hj, zero_mul]⟩
    by_cases hl : b < l
    · exact ⟨0, fun x y => by simp only [generated_vanish ρ hm hh hl, mul_zero, zero_mul]⟩
    obtain ⟨c, hc⟩ := h₁ (by omega)
    obtain ⟨d, hd⟩ := h₂ (by omega)
    exact ⟨c * d, fun x y => by simp only [hc, hd, pow_add]; ac_rfl⟩

/-- The subspace of polynomial functions spanned by pure powers. -/
def powers (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (j : ℕ) :
    Submodule k (V → k) :=
  Submodule.span k (Set.range (fun x : Dual k V => fun y => x y ^ j))

def purePower (j : ℕ) (x : Dual k V) : powers k V j :=
  ⟨fun y => x y ^ j, Submodule.subset_span ⟨x, rfl⟩⟩

theorem powers_homogeneous {j : ℕ} (F : powers k V j) : Homogeneous j F.val := by
  have hp (x : Dual k V) : Homogeneous j (fun y => x y ^ j) := by
    clear F
    induction j with
    | zero => simpa only [pow_zero] using Homogeneous.constant (V := V) (1 : k)
    | succ j ih => simpa only [pow_succ'] using Homogeneous.mul x ih
  exact Submodule.span_induction (s := Set.range (fun x : Dual k V => fun y => x y ^ j)) (p := fun f _ => Homogeneous j f)
    (fun _ ⟨x, hx⟩ => hx ▸ hp x) (.zero j)
    (fun _ _ _ _ h₁ h₂ => .add h₁ h₂) (fun c _ _ h => h.const_mul c) F.property

def powerAction (j : ℕ) : Representation k G (powers k V j) where
  toFun g := {
    toFun := fun F => ⟨fun y => F.val (ρ g⁻¹ y), by
      exact Submodule.span_induction (s := Set.range (fun x : Dual k V => fun y => x y ^ j))
        (p := fun f _ => (fun y => f (ρ g⁻¹ y)) ∈ powers k V j)
        (fun _ ⟨x, hx⟩ => hx ▸ (purePower j (ρ.dual g x)).property)
        (powers k V j).zero_mem
        (fun _ _ _ _ h₁ h₂ => (powers k V j).add_mem h₁ h₂)
        (fun c _ _ h => (powers k V j).smul_mem c h) F.property⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    ext F y
    change F.val (ρ (1 : G)⁻¹ y) = F.val y
    rw [inv_one, map_one, one_apply_eq_self]
  map_mul' g h := by
    ext F y
    change F.val (ρ (g * h)⁻¹ y) = F.val (ρ h⁻¹ (ρ g⁻¹ y))
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp]

theorem kernel_bihomogeneous [FiniteDimensional k V] {j : ℕ}
    (T : End k (powers k V j)) :
    Bihomogeneous j j (fun x y => (T (purePower j x)).val y) := by
  obtain ⟨L, hL⟩ := T.exists_extend
  have hb : Bihomogeneous j j (fun (x : Dual k V) y => x y ^ j) := by
    clear T L hL
    induction j with
    | zero =>
      simpa only [pow_zero, one_mul] using Bihomogeneous.pure
        (Homogeneous.constant (V := Dual k V) 1) (Homogeneous.constant (V := V) (1 : k))
    | succ j ih => simpa only [pow_succ'] using ih.euler
  have transfer {a b : ℕ} {F : Dual k V → V → k} (hf : Bihomogeneous a b F) :
      Bihomogeneous a j (fun x y => (L (F x)).val y) := by
    induction hf with
    | @pure f g h₁ _ =>
      have he (x : Dual k V) : (fun y => f x * g y) = f x • g := rfl
      simp only [he, map_smul]
      exact .pure h₁ (powers_homogeneous (L g))
    | @add F H _ _ ih₁ ih₂ =>
      have he (x : Dual k V) : (fun y => F x y + H x y) = F x + H x := rfl
      simp only [he, map_add]
      exact .add ih₁ ih₂
  rw [← hL]
  exact transfer hb

theorem kernel_invariant {j : ℕ}
    (T : (powerAction ρ j).IntertwiningMap (powerAction ρ j)) :
    InvariantSymbol ρ (fun x y => (T (purePower j x)).val y) := by
  intro g x y
  have h : purePower j (ρ.dual g x) = powerAction ρ j g (purePower j x) := rfl
  dsimp only
  rw [h, T.isIntertwining]
  change (T (purePower j x)).val (ρ g⁻¹ (ρ g y)) = _
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem no_gap_commutant [Fintype G] [CharZero k] [FiniteDimensional k V]
    [IsAlgClosed k] [ρ.IsIrreducible] (hr : 2 ≤ finrank k V)
    {j : ℕ} (h : ¬SymbolGap ρ j) :
    ∀ T : (powerAction ρ j).IntertwiningMap (powerAction ρ j), ∃ c : k, c • 1 = T := by
  intro T
  have hg : Generated ρ j j (fun x y => (T (purePower j x)).val y) :=
    Classical.byContradiction fun hn => h ⟨j, _, kernel_bihomogeneous T.toLinearMap,
      kernel_invariant ρ T, hn⟩
  obtain ⟨c, hc⟩ := generated_diagonal ρ hr hg rfl
  refine ⟨c, ?_⟩
  ext F y
  change (c • F).val y = (T F).val y
  suffices ∀ (v : V → k) (hv : v ∈ powers k V j),
      c • (⟨v, hv⟩ : powers k V j) = T ⟨v, hv⟩ by rw [this F.val F.property]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact Subtype.ext (funext fun z => (hc l z).symm)
  | zero => change c • (0 : powers k V j) = T 0; simp
  | add v w hv hw h₁ h₂ =>
    change c • ((⟨v, hv⟩ : powers k V j) + ⟨w, hw⟩) = T (⟨v, hv⟩ + ⟨w, hw⟩)
    rw [smul_add, map_add, h₁, h₂]
  | smul a v hv ih =>
    change c • (a • (⟨v, hv⟩ : powers k V j)) = T (a • (⟨v, hv⟩ : powers k V j))
    rw [smul_comm, map_smul, ih]

theorem powers_finite [FiniteDimensional k V] (j : ℕ) :
    Module.Finite k (powers k V j) := by
  have hb : Bihomogeneous j j (fun (x : Dual k V) y => x y ^ j) := by
    induction j with
    | zero =>
      simpa only [pow_zero, one_mul] using Bihomogeneous.pure
        (Homogeneous.constant (V := Dual k V) 1) (Homogeneous.constant (V := V) (1 : k))
    | succ j ih => simpa only [pow_succ'] using ih.euler
  have aux {a b : ℕ} {F : Dual k V → V → k} (hf : Bihomogeneous a b F) :
      ∃ S : Submodule k (V → k), S.FG ∧ ∀ x, F x ∈ S := by
    induction hf with
    | @pure f g _ _ =>
      exact ⟨_, Submodule.fg_span_singleton g, fun x =>
        Submodule.mem_span_singleton.mpr ⟨f x, rfl⟩⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨S, hS, h₁⟩ := ih₁
      obtain ⟨T, hT, h₂⟩ := ih₂
      exact ⟨_, hS.sup hT, fun x => Submodule.add_mem_sup (h₁ x) (h₂ x)⟩
  obtain ⟨S, hS, h⟩ := aux hb
  have : Module.Finite k S := Module.Finite.iff_fg.mpr hS
  have hle : powers k V j ≤ S := Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  exact Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

theorem no_gap_irreducible [Fintype G] [CharZero k] [FiniteDimensional k V]
    [IsAlgClosed k] [ρ.IsIrreducible] (hr : 2 ≤ finrank k V)
    {j : ℕ} (h : ¬SymbolGap ρ j) : (powerAction ρ j).IsIrreducible := by
  have := powers_finite (k := k) (V := V) j
  let σ := powerAction ρ j
  have : Nontrivial (powers k V j) := by
    have : Nontrivial V := nontrivial_of_finrank_pos (by omega : 0 < finrank k V)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one k hx
    refine ⟨0, purePower j l, fun h₀ => ?_⟩
    have he := congrArg (fun f : powers k V j => f.val x) h₀
    change (0 : k) = l x ^ j at he
    simp [hl] at he
  have hi : (1 : σ.IntertwiningMap σ) ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := exists_ne (0 : powers k V j)
    exact hx (congrArg (fun t : σ.IntertwiningMap σ => t x) he)
  have hs := (finrank_eq_one_iff_of_ne_zero' (1 : σ.IntertwiningMap σ) hi (K := k)).mpr (no_gap_commutant ρ hr h)
  exact irreducible_of_commutant σ (Module.finrank_pos_iff.mpr inferInstance) hs

open Polynomial

/-- Extract the first mixed coefficient by interpolation in a scalar parameter. -/
theorem mixed_power_mem [CharZero k] (l p : Dual k V) (j : ℕ) :
    (fun y => l y * p y ^ j) ∈ powers k V (j + 1) := by
  by_contra hn
  obtain ⟨f, hf, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let u (i : ℕ) : V → k := fun y => l y ^ i * p y ^ (j + 1 - i) * ↑((j + 1).choose i)
  let P : k[X] := ∑ i ∈ Finset.range (j + 2), C (f (u i)) * X ^ i
  have : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  have hP : P = 0 := by
    apply Polynomial.funext
    intro t
    have he : (∑ i ∈ Finset.range (j + 2), t ^ i • u i) =
        (purePower (j + 1) (t • l + p)).val := by
      funext y
      change _ = ((t • l + p) y) ^ (j + 1)
      rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_pow]
      simp only [Finset.sum_apply, Pi.smul_apply, u, smul_eq_mul, mul_pow, mul_assoc]
    have he' := congrArg f he
    have hmem := Submodule.mem_map_of_mem (f := f) (purePower (j + 1) (t • l + p)).property
    rw [hm] at hmem
    have hz : f (purePower (j + 1) (t • l + p)).val = 0 := hmem
    rw [hz, map_sum] at he'
    simpa only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
      map_smul, smul_eq_mul, mul_comm] using he'
  have hc := congrArg (fun Q : k[X] => Q.coeff 1) hP
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
    show 1 < j + 2 by omega, ite_true, coeff_zero] at hc
  have hu : u 1 = (↑(j+1) : k) • (fun y => l y * p y ^ j) := by
    funext y
    simp [u, mul_comm]
  rw [hu, map_smul, smul_eq_mul] at hc
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)) hf hc

def raisePower [CharZero k] (l : Dual k V) (j : ℕ) :
    powers k V j →ₗ[k] powers k V (j+1) where
  toFun F := ⟨fun y => l y * F.val y, by
    exact Submodule.span_induction (s := Set.range (fun x : Dual k V => fun y => x y ^ j))
      (p := fun f _ => (fun y => l y * f y) ∈ powers k V (j+1))
      (fun _ ⟨x, hx⟩ => hx ▸ mixed_power_mem l x j)
      (by simpa only [Pi.zero_apply, mul_zero] using! (powers k V (j+1)).zero_mem)
      (fun _ _ _ _ h₁ h₂ => by
        simp only [Pi.add_apply, mul_add]
        exact (powers k V (j+1)).add_mem h₁ h₂)
      (fun c _ _ h => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
        exact (powers k V (j+1)).smul_mem c h) F.property⟩
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

theorem line_polynomial {n : ℕ} {F : V → k} (h : Homogeneous n F) (y v : V) :
    ∃ p : k[X], ∀ t : k, p.eval t = F (y + t • v) := by
  induction h with
  | constant a => exact ⟨C a, fun _ => eval_C⟩
  | zero => exact ⟨0, fun _ => eval_zero⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    exact ⟨p + q, fun t => by simp only [eval_add, hp, hq]⟩
  | mul l _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨(C (l y) + X * C (l v)) * p, fun t => by
      simp only [eval_add, eval_mul, eval_X, eval_C, hp, map_add, map_smul, smul_eq_mul]⟩

theorem raise_injective [CharZero k] {l : Dual k V} {v : V} (hv : l v = 1) (j : ℕ) :
    Function.Injective (raisePower l j) := by
  have : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro F h
  apply Subtype.ext
  funext y
  have hz (w : V) (hw : l w ≠ 0) : F.val w = 0 :=
    (mul_eq_zero.mp (show l w * F.val w = 0 from
      congrArg (fun f : powers k V (j + 1) => f.val w) h)).resolve_left hw
  by_cases hy : l y = 0
  · obtain ⟨p, hp⟩ := line_polynomial (powers_homogeneous F) y v
    have h0 : p = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Finite.infinite_compl (Set.finite_singleton (0 : k))).mono
      intro t ht
      change t ≠ 0 at ht
      change p.eval t = eval t (0 : k[X])
      rw [hp, eval_zero]
      exact hz _ (by simp [hy, hv, ht])
    simpa [h0] using (hp 0).symm
  exact hz _ hy

/-- Pascal's inequality follows by restriction to a hyperplane. Multiplication
by its defining linear form injects the previous degree into the kernel. -/
theorem pascal_powers [CharZero k] [FiniteDimensional k V]
    {l : Dual k V} {v : V} (hv : l v = 1) (j : ℕ) :
    finrank k (powers k (LinearMap.ker l) (j+1)) + finrank k (powers k V j) ≤
      finrank k (powers k V (j+1)) := by
  have := powers_finite (k := k) (V := V) (j + 1)
  let W := LinearMap.ker l
  let R : powers k V (j + 1) →ₗ[k] (W → k) := {
    toFun := fun f y => f.val y.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hr : powers k W (j + 1) ≤ LinearMap.range R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := x.exists_extend
    refine ⟨purePower (j+1) y, ?_⟩
    funext z
    change y z.val ^ (j + 1) = x z ^ (j + 1)
    rw [← hy]
    rfl
  have hk : LinearMap.range (raisePower l j) ≤ LinearMap.ker R := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    funext z
    change l z.val * f.val z.val = 0
    rw [show l z.val = 0 from z.property, zero_mul]
  rw [← R.finrank_range_add_finrank_ker,
    ← LinearMap.finrank_range_of_inj (raise_injective hv j)]
  exact Nat.add_le_add (Submodule.finrank_mono hr) (Submodule.finrank_mono hk)

theorem powers_pos {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (h : 0 < finrank k W) (n : ℕ) : 1 ≤ finrank k (powers k W n) := by
    have := powers_finite (k := k) (V := W) n
    have : Nontrivial W := nontrivial_of_finrank_pos h
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one k hv
    refine Module.finrank_pos_iff.mpr ⟨0, purePower n l, fun he => ?_⟩
    have h0 := congrArg (fun f : powers k W n => f.val v) he
    change (0 : k) = l v ^ n at h0
    simp [hl] at h0

/-- Dimension lower bound for powers of linear forms without a basis assumption. -/
theorem powers_choose [CharZero k] [FiniteDimensional k V] (r j : ℕ)
    (hr : finrank k V = r + 1) :
    Nat.choose (r+j) r ≤ finrank k (powers k V j) := by
  induction r generalizing V j with
  | zero =>
    rw [Nat.choose_zero_right]
    exact powers_pos (by omega : 0 < finrank k V) j
  | succ r ih =>
    induction j with
    | zero =>
      rw [Nat.add_zero, Nat.choose_self]
      exact powers_pos (by omega : 0 < finrank k V) 0
    | succ j hj =>
      have : Nontrivial V := nontrivial_of_finrank_pos (by omega : 0 < finrank k V)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one k hv
      have hn : l ≠ 0 := by intro he; simp [he] at hl
      have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hn
      have h₁ := ih (V := LinearMap.ker l) (j+1) (by omega)
      apply le_trans _ (pascal_powers hl j)
      rw [Nat.add_succ, Nat.choose_succ_succ, show r.succ + j = r + (j + 1) by omega]
      exact Nat.add_le_add h₁ (by simpa only [Nat.succ_add, Nat.add_succ] using hj)

/-- In any gap-free order, the irreducibility of the power representation
forces the strict group-order bound. -/
theorem gap_free_bound [Fintype G] [CharZero k] [FiniteDimensional k V]
    [IsAlgClosed k] [ρ.IsIrreducible] (hr : 2 ≤ finrank k V)
    {δ : ℕ} (hd : 2 ≤ δ) (h : ¬SymbolGap ρ (δ-1)) :
    Nat.choose (finrank k V + δ - 2) (finrank k V - 1) ^ 2 ≤ Fintype.card G - 1 ∧
    δ ≤ Nat.sqrt (Fintype.card G - 1) := by
  have := powers_finite (k := k) (V := V) (δ-1)
  have := no_gap_irreducible ρ hr h
  have hlo := powers_choose (V := V) (k := k) (finrank k V - 1) (δ-1) (by omega)
  rw [show finrank k V - 1 + (δ - 1) = finrank k V + δ - 2 by omega] at hlo
  have hb := (choose_lower hr hd).trans hlo
  have hsq := irreducible_square (powerAction ρ (δ-1)) (hd.trans hb)
  rw [pow_two] at hsq
  rw [pow_two, Nat.le_sqrt]
  exact ⟨(Nat.mul_le_mul hlo hlo).trans hsq, (Nat.mul_le_mul hb hb).trans hsq⟩

/-- The two bounds of A(4) for the first symbol obstruction on an
irreducible representation of dimension at least two. -/
theorem irreducible_first_gap [Fintype G] [CharZero k] [FiniteDimensional k V]
    [IsAlgClosed k] [ρ.IsIrreducible] (hr : 2 ≤ finrank k V)
    (hinj : Function.Injective ρ) :
    ∃ δ, IsLeast {j : ℕ | SymbolGap ρ j} δ ∧ 2 ≤ δ ∧
      Nat.choose (finrank k V + δ - 2) (finrank k V - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      δ ≤ Nat.sqrt (Fintype.card G - 1) := by
  have : Nontrivial V := nontrivial_of_finrank_pos (by omega : 0 < finrank k V)
  obtain ⟨d, hl, hd, _, _⟩ := first_symbol_gap ρ hinj
    (no_linear_of_no_fixed ρ (fun _ => fixed_eq_zero ρ hr))
  exact ⟨d, hl, hd, gap_free_bound ρ hr hd (fun h => (show d ≤ d - 1 from hl.2 h).not_gt
    (by omega))⟩

end
end Nakai.Rigidity
@[expose] public section
namespace Nakai.Rigidity
noncomputable section
open Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {G : Type*} [Group G] {ρ : Representation k G V}
variable {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}

theorem Homogeneous.precompose {j : ℕ} {f : V → k} (h : Homogeneous j f) (L : W →ₗ[k] V) :
    Homogeneous j (fun y => f (L y)) := by
  induction h with
  | constant => exact .constant _
  | zero => exact .zero _
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul l _ ih => exact .mul (l.comp L) ih

theorem Bihomogeneous.pull {a j : ℕ} {F : Dual k V → V → k}
    (h : Bihomogeneous a j F) (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap σ) :
    Bihomogeneous a j (fun x y => F (x.comp p.toLinearMap) (i y)) := by
  induction h with
  | pure hf hg => exact .pure (hf.precompose p.toLinearMap.dualMap) (hg.precompose i.toLinearMap)
  | add _ _ h₁ h₂ => exact .add h₁ h₂

theorem InvariantSymbol.pull {F} (h : InvariantSymbol ρ F)
    (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap σ) :
    InvariantSymbol σ (fun x y => F (x.comp p.toLinearMap) (i y)) := by
  intro g x y
  have he : (σ.dual g x).comp p.toLinearMap = ρ.dual g (x.comp p.toLinearMap) := by
    ext z
    change x (σ g⁻¹ (p z)) = x (p (ρ g⁻¹ z))
    rw [p.isIntertwining]
  simp only [he, i.isIntertwining]
  exact h g _ _

theorem Generated.pull {a j F} (h : Generated ρ a j F)
    (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap σ) :
    Generated σ a j (fun x y => F (x.comp p.toLinearMap) (i y)) := by
  induction h with
  | zero => exact .zero _ _
  | basic hj hf hi => exact .basic hj (hf.pull i p) (hi.pull i p)
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul _ _ h₁ h₂ => exact .mul h₁ h₂

/-- A symbol obstruction on an equivariant direct summand lifts to the ambient action. -/
theorem summand_gap (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap σ)
    (hi : ∀ w : W, p (i w) = w) {j : ℕ} (h : SymbolGap σ j) : SymbolGap ρ j := by
  obtain ⟨a, F, hf, hI, hn⟩ := h
  refine ⟨a, _, hf.pull p i, hI.pull p i, fun hg => hn ?_⟩
  have he (x : Dual k W) : (x.comp p.toLinearMap).comp i.toLinearMap = x := by
    ext z
    exact congrArg x (hi z)
  simpa only [he, hi] using hg.pull i p

/-- The noncommutative rigidity bound for the first symbol obstruction,
using any irreducible direct summand of dimension at least two. -/
theorem summand_first_gap [Fintype G] [CharZero k] [FiniteDimensional k W]
    [IsAlgClosed k] [σ.IsIrreducible] (hr : 2 ≤ finrank k W)
    (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap σ) (hi : ∀ w : W, p (i w) = w)
    {δ : ℕ} (hδ : IsLeast {j : ℕ | SymbolGap ρ j} δ) :
    Nat.choose (finrank k W + δ - 2) (finrank k W - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      δ ≤ Nat.sqrt (Fintype.card G - 1) := by
  have hd : 2 ≤ δ := by
    by_contra! hn
    obtain ⟨_, _, hf, hI, hng⟩ := hδ.1
    exact hng (.basic (by omega) hf hI)
  apply gap_free_bound σ hr hd
  intro hh
  have := hδ.2 (summand_gap i p hi hh)
  omega

end
end Nakai.Rigidity
@[expose] public section
namespace Nakai.Rigidity
open Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {G : Type*} [Group G] {ρ : Representation k G V}
variable {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}

/-- A(4) for any irreducible constituent. Maschke supplies the retraction. -/
theorem constituent_bound [Fintype G] [CharZero k] [FiniteDimensional k W]
    [IsAlgClosed k] [σ.IsIrreducible] (hr : 2 ≤ finrank k W)
    (i : σ.IntertwiningMap ρ) (hi : Function.Injective i)
    {δ : ℕ} (hδ : IsLeast {j : ℕ | SymbolGap ρ j} δ) :
    Nat.choose (finrank k W + δ - 2) (finrank k W - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      δ ≤ Nat.sqrt (Fintype.card G - 1) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let I := Representation.IntertwiningMap.equivLinearMapAsModule σ ρ i
  have hI : Function.Injective I := fun _ _ he => hi he
  obtain ⟨P, hP⟩ := MonoidAlgebra.exists_leftInverse_of_injective I (LinearMap.ker_eq_bot.mpr hI)
  let p := (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm P
  exact summand_first_gap hr i p (fun w => LinearMap.congr_fun hP (σ.asModuleEquiv.symm w)) hδ

/-- Joint existence, scalar extremality and quantitative restriction
for the first gap of an arbitrary moving action with a given constituent. -/
theorem first_gap_bounds [Fintype G] [CharZero k] [Nontrivial V]
    [FiniteDimensional k W] [IsAlgClosed k] [σ.IsIrreducible]
    (hinj : Function.Injective ρ) (hfix : ∀ v : V, (∀ g, ρ g v = v) → v = 0)
    (hr : 2 ≤ finrank k W) (i : σ.IntertwiningMap ρ) (hi : Function.Injective i) :
    ∃ δ, IsLeast {j : ℕ | SymbolGap ρ j} δ ∧ 2 ≤ δ ∧ δ ≤ Fintype.card G ∧
      (δ = Fintype.card G ↔ ScalarAction ρ) ∧
      Nat.choose (finrank k W + δ - 2) (finrank k W - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      δ ≤ Nat.sqrt (Fintype.card G - 1) := by
  obtain ⟨δ, hg, hd, hm, hs⟩ := first_symbol_gap ρ hinj (no_linear_of_no_fixed ρ hfix)
  exact ⟨δ, hg, hd, hm, hs, constituent_bound hr i hi hg⟩

end Nakai.Rigidity
