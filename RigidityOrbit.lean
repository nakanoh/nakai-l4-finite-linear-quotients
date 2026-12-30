module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Scalar actions and the intermediate orbit coefficients

We test the orbit polynomial of a vector after evaluation by an arbitrary
linear form. All scalar-action and polynomial assertions concern the given
space, so this criterion can be applied to the moving summand.
-/

@[expose] public section
namespace Nakai.Rigidity
open Module Polynomial
variable {k G V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- An endomorphism preserving every hyperplane is scalar. -/
theorem scalar_of_hyperplanes (T : End k V)
    (h : ∀ (v : V) (f : Dual k V), f v = 0 → f (T v) = 0) :
    ∃ c : k, ∀ v, T v = c • v := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, fun _ => hV.elim _ _⟩
  have parallel (v : V) : ∃ a : k, a • v = T v := by
    apply Submodule.mem_span_singleton.mp
    by_contra hn
    obtain ⟨f, hfo, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hm : f v ∈ (Submodule.span k {v}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
    rw [hmap] at hm
    exact hfo (h v f hm)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k hx
  let c := f (T x)
  have hcf (y : V) : f (T y) = (f y) * c := by
    have hz := h (y - (f y) • x) f (by simp [hf])
    simpa [map_sub, sub_eq_zero, c] using hz
  have hne (y : V) (hy : f y ≠ 0) : T y = c • y := by
    obtain ⟨a, ha⟩ := parallel y
    have he := hcf y
    rw [← ha, map_smul, smul_eq_mul, mul_comm (f y)] at he
    rw [← ha, mul_right_cancel₀ hy he]
  refine ⟨c, fun y => ?_⟩
  by_cases hy : f y = 0
  · have hxy := hne (y + x) (by simp [hy, hf])
    rw [map_add, smul_add, hne x (by simp [hf])] at hxy
    exact add_right_cancel hxy
  · exact hne y hy

variable [Group G] [Fintype G] (ρ : Representation k G V)

/-- Each group element acts by one scalar on the entire space. -/
def ScalarAction : Prop := ∀ g : G, ∃ c : k, ∀ v : V, ρ g v = c • v

/-- Evaluation of the vector orbit polynomial in the direction f. -/
noncomputable def orbit (v : V) (f : Dual k V) : k[X] :=
  ∏ g : G, (X - C (f (ρ g v)))

/-- Vanishing of all intermediate coefficients, independently for each vector and form. -/
def NoIntermediate : Prop :=
  ∀ (v : V) (f : Dual k V) (i : ℕ), 0 < i → i < Fintype.card G →
    (orbit ρ v f).coeff i = 0

theorem orbit_root (v : V) (f : Dual k V) (g : G) :
    (orbit ρ v f).eval (f (ρ g v)) = 0 := by
  rw [orbit, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp)

theorem scalar_of_no_intermediate (h : NoIntermediate ρ) : ScalarAction ρ := by
  intro g
  apply scalar_of_hyperplanes
  intro v f hv
  have hdeg : (orbit ρ v f).natDegree = Fintype.card G := by simp [orbit]
  have hm : (orbit ρ v f).Monic := monic_prod_X_sub_C _ _
  have he : orbit ρ v f = X ^ Fintype.card G := by
    ext i
    rw [coeff_X_pow]
    split_ifs with hi
    · rw [hi, ← hdeg, hm.coeff_natDegree]
    rcases lt_or_gt_of_ne hi with hl | hl
    · by_cases hz : i = 0
      · rw [hz, coeff_zero_eq_eval_zero]
        simpa [hv] using orbit_root ρ v f 1
      · exact h v f i (Nat.pos_of_ne_zero hz) hl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hh := orbit_root ρ v f g
  rw [he, eval_pow, eval_X] at hh
  exact eq_zero_of_pow_eq_zero hh

/-- A faithful scalar action has the full orbit polynomial X^m minus a constant. -/
theorem orbit_scalar (hinj : Function.Injective ρ) (hs : ScalarAction ρ)
    (v : V) (f : Dual k V) :
    orbit ρ v f = X ^ Fintype.card G - C ((f v) ^ Fintype.card G) := by
  classical
  choose c hc using hs
  let b (g : G) := f (ρ g v)
  have hb (g : G) : b g = c g * f v := by simp [b, hc]
  by_cases hv : f v = 0
  · simp [orbit, hc, hv, zero_pow Fintype.card_pos.ne']
  have hbi : Function.Injective b := by
    intro x y he
    rw [hb, hb] at he
    apply hinj
    ext w
    rw [hc, hc, mul_right_cancel₀ hv he]
  have hpow (g : G) (n : ℕ) : ρ (g ^ n) v = c g ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, hc, smul_smul, pow_succ']
  let p : k[X] := X ^ Fintype.card G - C ((f v) ^ Fintype.card G)
  have hroot (g : G) : p.eval (b g) = 0 := by
    have he := congrArg f (hpow g (Fintype.card G))
    rw [pow_card_eq_one, map_one, one_apply_eq_self, map_smul, smul_eq_mul] at he
    have hc1 : c g ^ Fintype.card G = 1 :=
      mul_right_cancel₀ hv (he.symm.trans (one_mul _).symm)
    simp [p, hb, mul_pow, hc1]
  let s := Finset.univ.image b
  have hcard : s.card = p.natDegree := by
    simp only [s, Finset.card_image_of_injective _ hbi, Finset.card_univ, p, natDegree_X_pow_sub_C]
  have hm : p.Monic := monic_X_pow_sub_C _ Fintype.card_pos.ne'
  have hh : p.roots = s.val := by
    refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ hcard.ge hm.ne_zero
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact hroot g
  calc
    orbit ρ v f = ∏ x ∈ s, (X - C x) :=
      (Finset.prod_image (s := Finset.univ) (f := fun x : k => X - C x) hbi.injOn).symm
    _ = p := by
      rw [Finset.prod_eq_multiset_prod, ← hh]
      exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [hh]; exact hcard)

/-- The intermediate coefficients detect exactly the nonscalar faithful actions. -/
theorem scalar_iff_no_intermediate (hinj : Function.Injective ρ) :
    ScalarAction ρ ↔ NoIntermediate ρ := by
  refine ⟨fun hs v f i hi hlt => ?_, scalar_of_no_intermediate ρ⟩
  rw [orbit_scalar ρ hinj hs, coeff_sub, coeff_X_pow, coeff_C]
  simp [hi.ne', hlt.ne]

/-- Polynomial functions of degree d formed by summing products of d linear
forms, including the zero function in each degree. -/
inductive Homogeneous : ℕ → (V → k) → Prop where
  | constant (a : k) : Homogeneous 0 (fun _ => a)
  | zero (d : ℕ) : Homogeneous d (fun _ => 0)
  | add {d : ℕ} {f g : V → k} : Homogeneous d f → Homogeneous d g →
      Homogeneous d (fun x => f x + g x)
  | mul {d : ℕ} (l : Dual k V) {f : V → k} : Homogeneous d f →
      Homogeneous (d + 1) (fun x => l x * f x)

theorem Homogeneous.scale {d : ℕ} {f : V → k} (hf : Homogeneous d f) (a : k) (v : V) :
    f (a • v) = a ^ d * f v := by
  induction hf with
  | constant => simp
  | zero => simp
  | add _ _ hf hg => simp only [hf, hg, mul_add]
  | mul l _ ih => simp only [ih, map_smul, smul_eq_mul, pow_succ]; ac_rfl

/-- Each orbit coefficient is a homogeneous polynomial function. -/
theorem orbit_homogeneous (f : Dual k V) (i : ℕ) :
    Homogeneous (Fintype.card G - i) (fun v => (orbit ρ v f).coeff i) := by
  classical
  let L (g : G) : Dual k V := f.comp (ρ g)
  suffices ∀ (s : Finset G) (n : ℕ),
      Homogeneous (s.card - n) (fun v => (∏ g ∈ s, (X - C (L g v))).coeff n) by
    simpa only [Finset.card_univ, L, LinearMap.comp_apply, orbit] using this Finset.univ i
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n
    simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_sub]
    exact Homogeneous.constant _
  | @insert g s hg ih =>
    intro n
    simp only [Finset.prod_insert hg, Finset.card_insert_of_notMem hg,
      sub_mul, coeff_sub, coeff_C_mul]
    cases n with
    | zero =>
      simp only [coeff_X_mul_zero, zero_sub, Nat.sub_zero]
      simpa only [LinearMap.neg_apply, neg_mul, Nat.sub_zero] using
        Homogeneous.mul (-L g) (ih 0)
    | succ n =>
      simp only [coeff_X_mul, Nat.succ_sub_succ_eq_sub]
      by_cases hn : n < s.card
      · have h₁ := Homogeneous.mul (-L g) (ih (n + 1))
        rw [show s.card - (n + 1) + 1 = s.card - n by omega] at h₁
        simpa only [LinearMap.neg_apply, neg_mul, sub_eq_add_neg] using
          Homogeneous.add (ih n) h₁
      · have he (v : V) : (∏ g ∈ s, (X - C (L g v))).coeff (n + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_finsetProd_X_sub_C_eq_card]; omega)
        simpa only [he, mul_zero, sub_zero] using ih n

theorem orbit_invariant (v : V) (f : Dual k V) (g : G) :
    orbit ρ (ρ g v) f = orbit ρ v f := by
  apply Fintype.prod_equiv (Equiv.mulRight g)
  intro a
  change (X - C (f (ρ a (ρ g v)))) = X - C (f (ρ (a * g) v))
  rw [map_mul, mul_apply_eq_comp]

/-- Existence of a nonzero invariant homogeneous polynomial function of degree d. -/
def HasInvariant (d : ℕ) : Prop :=
  ∃ F : V → k, Homogeneous d F ∧ (∀ g x, F (ρ g x) = F x) ∧ ∃ x, F x ≠ 0

/-- A nonscalar action always has an invariant of strictly intermediate degree. -/
theorem nonscalar_witness (h : ¬ScalarAction ρ) :
    ∃ d, 0 < d ∧ d < Fintype.card G ∧ HasInvariant ρ d := by
  have hn : ¬NoIntermediate ρ := fun h₀ => h (scalar_of_no_intermediate ρ h₀)
  unfold NoIntermediate at hn
  push Not at hn
  obtain ⟨v, f, i, hi, hm, hn⟩ := hn
  refine ⟨Fintype.card G - i, by omega, by omega, _, orbit_homogeneous ρ f i,
    fun g x => ?_, v, hn⟩
  rw [orbit_invariant]

theorem scalar_lower (hinj : Function.Injective ρ) (hs : ScalarAction ρ)
    {d : ℕ} (hd : 0 < d) (h : HasInvariant ρ d) : Fintype.card G ≤ d := by
  classical
  choose c hc using hs
  obtain ⟨F, hF, hi, v, hv⟩ := h
  have hci : Function.Injective c := by
    intro x y he
    apply hinj
    ext w
    rw [hc, hc, he]
  let p : k[X] := X ^ d - C 1
  have hm : p.Monic := monic_X_pow_sub_C _ hd.ne'
  have hsub : (Finset.univ.image c).val ⊆ p.roots := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    have he := hi g v
    rw [hc, hF.scale] at he
    have hpow : c g ^ d = 1 := mul_right_cancel₀ hv (he.trans (one_mul _).symm)
    exact (mem_roots hm.ne_zero).mpr (by simp [IsRoot, p, hpow])
  have hle := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ hci, Finset.card_univ] at hle
  exact hle.trans_eq (natDegree_X_pow_sub_C _)

/-- The least positive invariant degree equals the group order exactly
for scalar actions. Here the degree is for polynomial functions on V alone. -/
theorem least_invariant_iff_scalar [Nontrivial V] (hinj : Function.Injective ρ) :
    IsLeast {d : ℕ | 0 < d ∧ HasInvariant ρ d} (Fintype.card G) ↔ ScalarAction ρ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨d, hd, hm, hi⟩ := nonscalar_witness ρ hn
    exact hm.not_ge (h.2 ⟨hd, hi⟩)
  intro hs
  refine ⟨⟨Fintype.card_pos, ?_⟩, fun _ h => scalar_lower ρ hinj hs h.1 h.2⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k hv
  refine ⟨fun x => (orbit ρ x f).coeff 0, orbit_homogeneous ρ f 0,
    fun g x => ?_, v, ?_⟩
  · simp only [orbit_invariant]
  · dsimp only
    rw [orbit_scalar ρ hinj hs, coeff_sub, coeff_X_pow, coeff_C_zero]
    simp [hf, Fintype.card_pos.ne]

end Nakai.Rigidity
