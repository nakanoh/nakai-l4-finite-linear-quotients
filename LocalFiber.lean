module
public import Fiber
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Stabilizer reduction for the symbol obstruction

For a graded family with a finite action, let the point be a character of the
ambient algebra (only its restriction to degree zero is used). We construct
the restriction isomorphism on the fiber, without assuming surjectivity or a
description of the kernel. The proof uses a separator of the finite orbit,
the orbit polynomial in degree zero and a transfer sum. The full group and
the stabilizer may act nonfaithfully.
-/

@[expose] public section
noncomputable section
namespace Nakai
open Finset

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {U : Pieces F A} {G : Type*} [Group G]

/-- A finite action preserving a family of homogeneous pieces, and a point. -/
structure LocalAction (U : Pieces F A) (G : Type*) [Group G] where
  ρ : G →* (A →ₐ[F] A)
  stable : ∀ g i x, x ∈ U.part i → ρ g x ∈ U.part i
  p : A →ₐ[F] F

namespace LocalAction
variable (L : LocalAction U G)

abbrev fixed : Pieces F A := U.fixed L.ρ

def stabilizer : Subgroup G where
  carrier := {g | ∀ x ∈ U.part 0, L.p (L.ρ g x) = L.p x}
  one_mem' := by intro x _; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh x hx
    rw [map_mul, AlgHom.mul_apply, hg _ (L.stable h _ _ hx), hh _ hx]
  inv_mem' := by
    intro g hg x hx
    have e := hg _ (L.stable g⁻¹ _ _ hx)
    rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
    exact e.symm

def atPoint : LocalAction U L.stabilizer where
  ρ := L.ρ.comp L.stabilizer.subtype
  stable := fun g => L.stable g
  p := L.p

/-- The maximal ideal in the invariant coefficient algebra at the point. -/
def coeff : Set A := {s | s ∈ L.fixed.part 0 ∧ L.p s = 0}

/-- The extension of the point ideal to a homogeneous piece before taking invariants. -/
def multiples (j : ℕ) : Submodule F A :=
  Submodule.span F {x | ∃ s ∈ L.coeff, ∃ y ∈ U.part j, s * y = x}

theorem scalar_mul {s y : A} {j : ℕ} (hs : s ∈ L.coeff) (hy : y ∈ U.part j) :
    s * y ∈ L.multiples j := Submodule.subset_span ⟨s, hs, y, hy, rfl⟩

theorem scalar_mem {s : A} (hs : s ∈ L.coeff) : s ∈ L.multiples 0 := by
  simpa only [mul_one] using L.scalar_mul hs U.unit_mem

theorem mul_right {i j : ℕ} {x y : A} (hx : x ∈ L.multiples i) (hy : y ∈ U.part j) :
    x * y ∈ L.multiples (i + j) := by
  unfold multiples at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨s,hs,a,ha,rfl⟩ := h
    rw [mul_assoc]
    exact L.scalar_mul hs (U.mul_mem ha hy)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem mul_zero_left {j : ℕ} {x y : A} (hx : x ∈ L.multiples 0) (hy : y ∈ U.part j) :
    x * y ∈ L.multiples j := by
  simpa only [zero_add] using L.mul_right hx hy

theorem act_mem {j : ℕ} {x : A} (hx : x ∈ L.multiples j) (g : G) :
    L.ρ g x ∈ L.multiples j := by
  unfold multiples at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨s,hs,a,ha,rfl⟩ := h
    rw [map_mul, hs.1.2 g]
    exact L.scalar_mul hs (L.stable g _ _ ha)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable [Fintype G]

def transfer (x : A) : A := ∑ g, L.ρ g x

theorem transfer_fixed {j : ℕ} {x : A} (hx : x ∈ U.part j) :
    L.transfer x ∈ L.fixed.part j := by
  refine ⟨(U.part j).sum_mem fun g _ => L.stable g _ _ hx, ?_⟩
  intro h
  rw [transfer, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => by
    change L.ρ h (L.ρ g x) = L.ρ (h*g) x
    rw [map_mul, AlgHom.mul_apply])

theorem mul_coeff {x y : A} (hx : x ∈ U.part 0) (hy : y ∈ U.part 0) :
    x * y ∈ U.part 0 := U.mul_mem hx hy

theorem prod_coeff {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, f i ∈ U.part 0) : ∏ i ∈ s, f i ∈ U.part 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact U.unit_mem
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact mul_coeff (hf i (mem_insert_self _ _)) (ih fun k hk => hf k (mem_insert_of_mem hk))

theorem power_coeff {x : A} (hx : x ∈ U.part 0) (n : ℕ) : x^n ∈ U.part 0 := by
  induction n with
  | zero => rw [pow_zero]; exact U.unit_mem
  | succ n ih => rw [pow_succ]; exact mul_coeff ih hx

variable [CharZero F]

/-- A coefficient vanishing on the orbit has its group-order power in the extended
ideal. Expand the orbit polynomial at the coefficient and sum over translates of
the roots. Every non-leading coefficient is a transfer vanishing at the point. -/
theorem orbit_power {x : A} (hx : x ∈ U.part 0) (hz : ∀ g, L.p (L.ρ g x) = 0) :
    x ^ Fintype.card G ∈ L.multiples 0 := by
  classical
  let term (t : Finset G) := L.transfer (∏ h ∈ t, -(L.ρ h x)) * ∏ _h ∈ tᶜ, x
  have hsum : ∑ t : Finset G, term t = 0 := by
    unfold term transfer
    simp only [sum_mul, map_prod, map_neg]
    rw [sum_comm]
    refine sum_eq_zero fun g _ => ?_
    rw [← Fintype.prod_add]
    apply prod_eq_zero (mem_univ g⁻¹)
    rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    exact neg_add_cancel x
  have hrest : ∑ t ∈ univ.erase (∅ : Finset G), term t ∈ L.multiples 0 := by
    apply Submodule.sum_mem
    intro t ht
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1
    refine L.scalar_mul ⟨L.transfer_fixed
      (prod_coeff t _ fun i _ => (U.part 0).neg_mem (L.stable i _ _ hx)), ?_⟩
      (prod_coeff _ _ fun _ _ => hx)
    rw [transfer, map_sum]
    apply sum_eq_zero
    intro g _
    rw [map_prod, map_prod]
    apply prod_eq_zero ha
    rw [map_neg, map_neg, ← AlgHom.mul_apply, ← map_mul, hz, neg_zero]
  have h0 : term ∅ ∈ L.multiples 0 := by
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset G))] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ hrest
  simp only [term, prod_empty, transfer, map_one, sum_const, card_univ, compl_empty,
    prod_const, ← Nat.cast_smul_eq_nsmul F, smul_mul_assoc, one_mul] at h0
  exact ((L.multiples 0).smul_mem_iff
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : F) ≠ 0)).mp h0

omit [Fintype G] [CharZero F] in
private theorem distinguish {g : G} (hg : g ∉ L.stabilizer) :
    ∃ x ∈ U.part 0, L.p x = 1 ∧ L.p (L.ρ g x) = 0 := by
  change ¬ ∀ x ∈ U.part 0, L.p (L.ρ g x) = L.p x at hg
  push Not at hg
  obtain ⟨x,hx,hne⟩ := hg
  let c := L.p (L.ρ g x)
  have hn : L.p x - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨(L.p x - c)⁻¹ • (x - c • (1 : A)), (U.part 0).smul_mem _
    ((U.part 0).sub_mem hx ((U.part 0).smul_mem _ U.unit_mem)), ?_, ?_⟩
  · rw [map_smul, map_sub, map_smul, map_one, smul_eq_mul c, mul_one, smul_eq_mul,
      inv_mul_cancel₀ hn]
  · simp only [map_smul, map_sub, map_one, smul_eq_mul c, mul_one,
      show L.p (L.ρ g x) = c from rfl, sub_self, smul_zero]

omit [CharZero F] in
/-- Finite interpolation at a single orbit point by a stabilizer-invariant function. -/
theorem separate :
    ∃ x ∈ L.atPoint.fixed.part 0, L.p x = 1 ∧
      ∀ g ∉ L.stabilizer, L.p (L.ρ g x) = 0 := by
  classical
  let T := {g : G // g ∉ L.stabilizer}
  choose f hm hp hq using fun g : T => L.distinguish g.property
  let a := ∏ g, f g
  have ha : a ∈ U.part 0 := prod_coeff _ f fun i _ => hm i
  have pa : L.p a = 1 := by simp only [a, map_prod, hp, prod_const_one]
  have qa (g : G) (hg : g ∉ L.stabilizer) : L.p (L.ρ g a) = 0 := by
    unfold a
    rw [map_prod, map_prod]
    exact prod_eq_zero (mem_univ (⟨g,hg⟩ : T)) (hq ⟨g,hg⟩)
  refine ⟨∏ k : L.stabilizer, L.ρ k.val a,
    ⟨prod_coeff _ _ fun k _ => L.stable k.val _ _ ha, ?_⟩, ?_, ?_⟩
  · intro k
    change L.ρ k.val _ = _
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft k) _ _ fun m => by
      change L.ρ k.val (L.ρ m.val a) = L.ρ (k.val*m.val) a
      rw [map_mul, AlgHom.mul_apply]
  · rw [map_prod]
    exact prod_eq_one fun k _ => (k.property _ ha).trans pa
  · intro g hg
    rw [map_prod, map_prod]
    apply prod_eq_zero (mem_univ (1 : L.stabilizer))
    change L.p (L.ρ g (L.ρ 1 a)) = 0
    rw [map_one]
    exact qa g hg

/-- The group-order power makes distinct translates orthogonal modulo the
full group ideal. No assumption on local coordinates or jets is needed. -/
theorem orthogonal :
    ∃ r ∈ L.atPoint.fixed.part 0, L.p r = 1 ∧
      (∀ g ∉ L.stabilizer, L.p (L.ρ g r) = 0) ∧
      ∀ g ∉ L.stabilizer, r * L.ρ g r ∈ L.multiples 0 := by
  obtain ⟨x,hx,hp,hq⟩ := L.separate
  refine ⟨x ^ Fintype.card G, power_coeff (U := L.atPoint.fixed) hx _,
    by rw [map_pow, hp, one_pow], ?_, ?_⟩
  · intro g hg
    rw [map_pow, map_pow, hq g hg, zero_pow Fintype.card_ne_zero]
  · intro g hg
    rw [map_pow, ← mul_pow]
    apply L.orbit_power (mul_coeff hx.1 (L.stable g _ _ hx.1))
    intro h
    rw [map_mul, map_mul, ← AlgHom.mul_apply, ← map_mul L.ρ]
    by_cases hh : h ∈ L.stabilizer
    · rw [hq (h*g) (fun e => hg ((L.stabilizer.mul_mem_cancel_left hh).mp e)), mul_zero]
    · rw [hq h hh, zero_mul]

abbrev mass : F := (Nat.card L.stabilizer : F)

theorem mass_ne_zero : L.mass ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

omit [CharZero F] in
private theorem split_transfer [DecidablePred (· ∈ L.stabilizer)] {x : A} {j : ℕ}
    (hx : x ∈ L.atPoint.fixed.part j) :
    L.transfer x = L.mass • x + ∑ g : {g : G // g ∉ L.stabilizer}, L.ρ g.val x := by
  rw [transfer, ← Fintype.sum_subtype_add_sum_subtype (· ∈ L.stabilizer)]
  have key (g : {g : G // g ∈ L.stabilizer}) : L.ρ g.val x = x := hx.2 g
  rw [mass, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  simp only [key, sum_const, card_univ]

omit [CharZero F] in
theorem transfer_eval {x : A} (hx : x ∈ L.atPoint.fixed.part 0)
    (hq : ∀ g ∉ L.stabilizer, L.p (L.ρ g x) = 0) :
    L.p (L.transfer x) = L.mass * L.p x := by
  classical
  rw [L.split_transfer hx, map_add, map_smul, smul_eq_mul, map_sum,
    sum_eq_zero fun g _ => hq _ g.property, add_zero]


omit [CharZero F] [Fintype G] in
theorem restricted_fixed {j : ℕ} {x : A} (hx : x ∈ L.fixed.part j) :
    x ∈ L.atPoint.fixed.part j := ⟨hx.1, fun g => hx.2 g.val⟩

omit [CharZero F] [Fintype G] in
theorem restricted_multiples (j : ℕ) : L.multiples j ≤ L.atPoint.multiples j := by
  apply Submodule.span_le.mpr
  rintro x ⟨s,hs,y,hy,rfl⟩
  exact L.atPoint.scalar_mul ⟨L.restricted_fixed hs.1, hs.2⟩ hy

omit [CharZero F] [Fintype G] in
private theorem times {x y : A} {j : ℕ} (hx : x ∈ U.part 0) (hy : y ∈ U.part j) :
    x * y ∈ U.part j := by simpa only [zero_add] using U.mul_mem hx hy

omit [CharZero F] in
private theorem transfer_error {r : A} (hr : r ∈ L.atPoint.fixed.part 0)
    (ho : ∀ g ∉ L.stabilizer, r * L.ρ g r ∈ L.multiples 0) {j : ℕ}
    {x : A} (hx : x ∈ L.atPoint.fixed.part j) :
    r * L.transfer (r*x) - L.mass • (r^2*x) ∈ L.multiples j := by
  classical
  rw [L.split_transfer (times hr hx), mul_add, mul_smul_comm, ← mul_assoc, ← sq,
    add_sub_cancel_left, mul_sum]
  apply Submodule.sum_mem
  intro g _
  rw [map_mul, ← mul_assoc]
  exact L.mul_zero_left (ho _ g.property) (L.stable g.val _ _ hx.1)

/-- Every stabilizer-invariant class admits a full group invariant representative. -/
theorem lift {j : ℕ} {y : A} (hy : y ∈ L.atPoint.fixed.part j) :
    ∃ x ∈ L.fixed.part j, x - y ∈ L.atPoint.multiples j := by
  obtain ⟨r,hr,hp,_,ho⟩ := L.orthogonal
  let z := L.transfer (r*y)
  have hz : z ∈ L.fixed.part j := L.transfer_fixed (times hr.1 hy.1)
  have e : r * z - L.mass • (r^2*y) ∈ L.atPoint.multiples j :=
    L.restricted_multiples j (L.transfer_error hr ho hy)
  have sub {a : A} (ha : a ∈ L.atPoint.fixed.part 0) (hpa : L.p a = 1) :
      a - 1 ∈ L.atPoint.coeff :=
    ⟨(L.atPoint.fixed.part 0).sub_mem ha L.atPoint.fixed.unit_mem, by
      change L.p (a - 1) = 0
      rw [map_sub, map_one, hpa, sub_self]⟩
  have e₁ := L.atPoint.scalar_mul (sub hr hp) hz.1
  have e₂ := L.atPoint.scalar_mul (sub (power_coeff hr 2) (by rw [map_pow,hp,one_pow])) hy.1
  refine ⟨L.mass⁻¹ • z, (L.fixed.part j).smul_mem _ hz, ?_⟩
  have e₃ := (L.atPoint.multiples j).add_mem ((L.atPoint.multiples j).sub_mem e e₁)
      ((L.atPoint.multiples j).smul_mem L.mass e₂)
  apply ((L.atPoint.multiples j).smul_mem_iff L.mass_ne_zero).mp
  rw [smul_sub, smul_inv_smul₀ L.mass_ne_zero]
  convert e₃ using 1
  simp only [Algebra.smul_def]
  ring

/-- A full group invariant in the stabilizer ideal already belongs to the full
group ideal. First multiply by the square of the separator, then transfer. -/
theorem descend {j : ℕ} {x : A} (hx : x ∈ L.fixed.part j)
    (hm : x ∈ L.atPoint.multiples j) : x ∈ L.multiples j := by
  obtain ⟨r,hr,hp,hq,ho⟩ := L.orthogonal
  have key (s : A) (hs : s ∈ L.atPoint.coeff) : r^2*s ∈ L.multiples 0 := by
    have ht : L.transfer (r*s) ∈ L.coeff := by
      refine ⟨L.transfer_fixed (mul_coeff hr.1 hs.1.1), ?_⟩
      rw [L.transfer_eval (mul_coeff hr hs.1) (by
        intro g hg
        rw [map_mul, map_mul, hq g hg, zero_mul]), map_mul,
          show L.p s = 0 from hs.2, mul_zero, mul_zero]
    have he := L.transfer_error hr ho hs.1
    have ha := L.scalar_mul ht hr.1
    rw [mul_comm] at ha
    have hb := (L.multiples 0).sub_mem ha he
    rw [sub_sub_cancel] at hb
    exact ((L.multiples 0).smul_mem_iff L.mass_ne_zero).mp hb
  have e : r^2*x ∈ L.multiples j := by
    clear hx
    unfold multiples at hm
    induction hm using Submodule.span_induction with
    | mem x h =>
      obtain ⟨s,hs,y,hy,rfl⟩ := h
      rw [← mul_assoc]
      exact L.mul_zero_left (key s hs) hy
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have e₁ : L.transfer (r^2)*x ∈ L.multiples j := by
    rw [transfer, sum_mul]
    refine Submodule.sum_mem _ fun g _ => ?_
    have hg := L.act_mem e g
    rw [map_mul, hx.2 g] at hg
    exact hg
  have e₂ : L.transfer (r^2) - L.mass • (1 : A) ∈ L.coeff := by
    refine ⟨(L.fixed.part 0).sub_mem (L.transfer_fixed (power_coeff hr.1 2))
      ((L.fixed.part 0).smul_mem _ L.fixed.unit_mem), ?_⟩
    rw [map_sub, L.transfer_eval (power_coeff hr 2) (by
      intro g hg
      rw [map_pow, map_pow, hq g hg, zero_pow (by decide : 2 ≠ 0)]),
      map_pow, hp, one_pow, map_smul, map_one, smul_eq_mul, sub_self]
  have e₃ := (L.multiples j).sub_mem e₁ (L.scalar_mul e₂ hx.1)
  rw [sub_mul, sub_sub_cancel, smul_mul_assoc, one_mul] at e₃
  exact ((L.multiples j).smul_mem_iff L.mass_ne_zero).mp e₃


/-- Multiples in the fixed space are the invariant part of the extension
to the full piece. This uses transfer only on the non-scalar factors. -/
theorem fixed_ideal {j : ℕ} (x : L.fixed.part j) :
    x ∈ L.fixed.multipleSpace L.coeff j ↔ x.val ∈ L.multiples j := by
  let W := L.fixed.multipleSpace L.coeff j
  constructor
  · intro hx
    suffices W ≤ (L.multiples j).comap (L.fixed.part j).subtype from this hx
    apply Submodule.span_le.mpr
    rintro a ⟨s,hs,y,hy⟩
    change a.val ∈ L.multiples j
    rw [← hy]
    exact L.scalar_mul hs y.property.1
  · intro hx
    let M := W.map (L.fixed.part j).subtype
    have avg {z : A} (hz : z ∈ L.multiples j) : L.transfer z ∈ M := by
      unfold multiples at hz
      induction hz using Submodule.span_induction with
      | mem z h =>
        obtain ⟨s,hs,y,hy,rfl⟩ := h
        refine ⟨⟨s*L.transfer y, times hs.1 (L.transfer_fixed hy)⟩,
          Submodule.subset_span ⟨s,hs,⟨L.transfer y, L.transfer_fixed hy⟩,rfl⟩, ?_⟩
        change s * L.transfer y = L.transfer (s*y)
        simp only [transfer, mul_sum, map_mul, hs.1.2]
      | zero => simp only [transfer, map_zero, sum_const_zero]; exact M.zero_mem
      | add a b _ _ ha hb =>
        rw [show L.transfer (a+b) = L.transfer a + L.transfer b by
          simp only [transfer, map_add, sum_add_distrib]]
        exact M.add_mem ha hb
      | smul c a _ ha =>
        rw [show L.transfer (c • a) = c • L.transfer a by
          simp only [transfer, map_smul, smul_sum]]
        exact M.smul_mem _ ha
    have ht := avg hx
    simp only [transfer, x.property.2, sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul F] at ht
    obtain ⟨w,hw,he⟩ := (M.smul_mem_iff
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : F) ≠ 0)).mp ht
    exact (show w = x from Subtype.ext he) ▸ hw

def restrict (j : ℕ) : L.fixed.part j →ₗ[F] L.atPoint.fixed.part j :=
  Submodule.inclusion (fun _ => L.restricted_fixed)

omit [CharZero F] [Fintype G] in
theorem restrict_products (j : ℕ) :
    (L.fixed.productSpace j).map (L.restrict j) ≤ L.atPoint.fixed.productSpace j := by
  rw [Pieces.productSpace, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,⟨w,hw,e⟩,rfl⟩
  refine Submodule.subset_span ⟨w.map (L.restrict 1), by rw [List.length_map,hw], ?_⟩
  rw [List.map_map]
  exact e

private theorem lift_word (w : List (L.atPoint.fixed.part 1)) :
    ∃ l : List (L.fixed.part 1), l.length = w.length ∧
      (l.map Subtype.val).prod - (w.map Subtype.val).prod ∈ L.atPoint.multiples w.length := by
  induction w with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a w ih =>
    obtain ⟨x,hx,e⟩ := L.lift a.property
    obtain ⟨l,hl,he⟩ := ih
    refine ⟨⟨x,hx⟩ :: l, by rw [List.length_cons,List.length_cons,hl], ?_⟩
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,List.length_cons]
    have h₁ := L.atPoint.mul_right he hx.1
    have h₂ := L.atPoint.mul_right e (L.atPoint.fixed.word_mem w).1
    rw [Nat.add_comm 1] at h₂
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring


theorem lift_products {j : ℕ} (y : L.atPoint.fixed.part j)
    (hy : y ∈ L.atPoint.fixed.productSpace j) :
    ∃ x ∈ L.fixed.productSpace j, (L.restrict j x - y).val ∈ L.atPoint.multiples j := by
  unfold Pieces.productSpace at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,hl,he⟩ := hy
    obtain ⟨w,hw,hd⟩ := L.lift_word l
    have hlen := hw.trans hl
    refine ⟨⟨_, show (w.map Subtype.val).prod ∈ L.fixed.part j by
      rw [← hlen]; exact L.fixed.word_mem w⟩, Submodule.subset_span ⟨w,hlen,rfl⟩, ?_⟩
    rw [hl,he] at hd
    exact hd
  | zero => exact ⟨0, Submodule.zero_mem _, by
      rw [map_zero,sub_self]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,hx,ex⟩ := ha
    obtain ⟨y,hy,ey⟩ := hb
    refine ⟨x+y, Submodule.add_mem _ hx hy, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ex ey
  | smul c a _ ha =>
    obtain ⟨x,hx,ex⟩ := ha
    refine ⟨c • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [map_smul, ← smul_sub c (L.restrict j x) a]
    exact Submodule.smul_mem _ _ ex

abbrev relations (j : ℕ) :=
  L.fixed.productSpace j ⊔ L.fixed.multipleSpace L.coeff j

theorem restrict_kernel (j : ℕ) :
    (L.atPoint.relations j).comap (L.restrict j) = L.relations j := by
  classical
  ext x
  rw [Submodule.mem_comap]
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc,hd⟩ := L.lift_products a ha
    refine Submodule.mem_sup.mpr ⟨c,hc,x-c,(L.fixed_ideal _).mpr
      (L.descend (x-c).property ?_),add_sub_cancel _ _⟩
    change (L.restrict j (x-c)).val ∈ _
    rw [map_sub, ← he, add_comm a, add_sub_assoc, ← neg_sub (L.restrict j c) a, ← sub_eq_add_neg]
    exact Submodule.sub_mem _ ((L.atPoint.fixed_ideal _).mp hb) hd
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup
      (L.restrict_products j (Submodule.mem_map_of_mem ha))
      ((L.atPoint.fixed_ideal _).mpr (L.restricted_multiples j ((L.fixed_ideal _).mp hb)))

/-- Restriction of invariants induces the isomorphism of symbol obstruction
fibers at an arbitrary point and at the same point for its stabilizer. -/
def stabilizer_fiber (j : ℕ) :
    L.fixed.reducedDefect L.coeff j ≃ₗ[F]
      L.atPoint.fixed.reducedDefect L.atPoint.coeff j := by
  classical
  let t := (L.atPoint.relations j).mkQ.comp (L.restrict j)
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨a,rfl⟩ := (L.atPoint.relations j).mkQ_surjective y
    obtain ⟨x,hx,he⟩ := L.lift a.property
    refine ⟨⟨x,hx⟩, ?_⟩
    change (L.atPoint.relations j).mkQ (L.restrict j ⟨x,hx⟩) = _
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.mem_sup_right ((L.atPoint.fixed_ideal _).mpr he)
  refine (Submodule.quotientQuotientEquivQuotientSup _ _).trans
    ((Submodule.quotEquivOfEq _ _ ?_).trans ((t.quotKerEquivOfSurjective ht).trans
      (Submodule.quotientQuotientEquivQuotientSup _ _).symm))
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, L.restrict_kernel]


/-- The degreewise coinvariants of the invariant symbol space. -/
abbrev coinvariantPiece (j : ℕ) :=
  L.fixed.part j ⧸ L.fixed.multipleSpace L.coeff j

/-- The image of the span of words in the degree-one classes. -/
abbrev coinvariantProducts (j : ℕ) :=
  (L.fixed.productSpace j).map (L.fixed.multipleSpace L.coeff j).mkQ

/-- The local dimension formula in the symbol model, with every ingredient
defined before passage to any chosen coordinates on a stabilizer slice. -/
theorem stabilizer_fiber_dim (j : ℕ)
    [FiniteDimensional F (L.atPoint.coinvariantPiece j)] :
    Module.finrank F (L.fixed.reducedDefect L.coeff j) =
      Module.finrank F (L.atPoint.coinvariantPiece j) -
      Module.finrank F (L.atPoint.coinvariantProducts j) := by
  rw [(L.stabilizer_fiber j).finrank_eq, ← Submodule.finrank_quotient]
  exact LinearEquiv.finrank_eq ((Submodule.quotientQuotientEquivQuotientSup _ _).trans
    ((Submodule.quotEquivOfEq _ _ (sup_comm _ _)).trans
      (Submodule.quotientQuotientEquivQuotientSup _ _).symm))

end LocalAction
end Nakai
end
