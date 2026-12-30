module

public import OperatorBridge

/-!
# Lifting invariant symbols by averaging

An action by algebra automorphisms acts by conjugation on the filtered
endomorphisms. An invariant symbol represented by an ambient differential
operator has an invariant representative of the same order. The construction
also restricts such representatives to the fixed algebra.
-/

@[expose] public section
noncomputable section
namespace Nakai

variable {K S G : Type*} [CommRing S] [Group G]

section Action
variable [CommRing K] [Algebra K S] (ρ : G →* (S →ₐ[K] S))

/-- The coefficient algebra fixed by an arbitrary group of algebra maps. -/
def fixedRing : Subalgebra K S where
  carrier := {s | ∀ g, ρ g s = s}
  zero_mem' := fun g => map_zero (ρ g)
  one_mem' := fun g => map_one (ρ g)
  add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g]
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ha g, hb g]
  algebraMap_mem' := fun c g => (ρ g).commutes c

theorem mem_fixedRing (a : S) : a ∈ fixedRing ρ ↔ ∀ g, ρ g a = a := Iff.rfl

theorem exists_restriction (P : Module.End K S)
    (hP : ∀ g a, P (ρ g a) = ρ g (P a)) :
    ∃ D : Module.End K (fixedRing ρ), ∀ a : fixedRing ρ, P a.val = (D a).val := by
  let d : Module.End K (fixedRing ρ) :=
    { toFun := fun a => ⟨P a.val, fun g => by rw [← hP, a.property g]⟩
      map_add' := fun a b => Subtype.ext (map_add P a.val b.val)
      map_smul' := fun c a => Subtype.ext (map_smul P c a.val) }
  exact ⟨d, fun _ => rfl⟩

theorem action_cancel (g : G) (s : S) : ρ g (ρ g⁻¹ s) = s := by
  rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem action_cancel' (g : G) (s : S) : ρ g⁻¹ (ρ g s) = s := by
  rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

/-- Conjugation by a group element, linear in the operator over the base. -/
def conjugateOp (g : G) : Module.End K S →ₗ[K] Module.End K S where
  toFun P := (ρ g).toLinearMap.comp (P.comp (ρ g⁻¹).toLinearMap)
  map_add' P Q := by ext x; simp
  map_smul' c P := by ext x; simp

theorem conjugateOp_apply (g : G) (P : Module.End K S) (a : S) :
    conjugateOp ρ g P a = ρ g (P (ρ g⁻¹ a)) := rfl

theorem conjugateOp_mul (g h : G) (P : Module.End K S) :
    conjugateOp ρ g (conjugateOp ρ h P) = conjugateOp ρ (g*h) P := by
  ext a
  simp only [conjugateOp_apply, mul_inv_rev, map_mul, AlgHom.mul_apply]

theorem conjugateOp_delta (g : G) (P : Module.End K S) (a : S) :
    deltaOp K S a (conjugateOp ρ g P) =
      conjugateOp ρ g (deltaOp K S (ρ g⁻¹ a) P) := by
  ext b
  simp only [conjugateOp_apply, deltaOp_apply, map_sub, map_mul, action_cancel]

theorem conjugateOp_order (g : G) {P : Module.End K S} {j : ℕ} (hP : P ∈ diffOrder K S j) :
    conjugateOp ρ g P ∈ diffOrder K S j := by
  induction j generalizing P with
  | zero =>
    obtain ⟨a,rfl⟩ := order_zero_iff.mp hP
    refine order_zero_iff.mpr ⟨ρ g a, ?_⟩
    ext b
    simp only [LinearMap.mulLeft_apply, conjugateOp_apply, map_mul, action_cancel]
  | succ j ih =>
    rw [order_succ_iff]
    intro a
    rw [conjugateOp_delta]
    exact ih (order_succ_iff.mp hP _)

theorem conjugateOp_iter (g : G) (P : Module.End K S) (l : List S) :
    iterDelta (conjugateOp ρ g P) l =
      conjugateOp ρ g (iterDelta P (l.map (ρ g⁻¹))) := by
  induction l generalizing P with
  | nil => rfl
  | cons a l ih => rw [iterDelta, conjugateOp_delta, ih, List.map_cons, iterDelta]

theorem conjugateOp_symbol (g : G) (P : Module.End K S) (l : List S) :
    topSymbol (conjugateOp ρ g P) l = ρ g (topSymbol P (l.map (ρ g⁻¹))) := by
  rw [topSymbol, conjugateOp_iter, conjugateOp_apply, map_one, topSymbol]

/-- The action on the actual symbol is equivalent to conjugation modulo
strictly lower order. This direction does not use finiteness. -/
theorem invariant_symbol_iff {j : ℕ} {P : Module.End K S} (hP : P ∈ diffOrder K S j) :
    (∀ g (l : List S), l.length = j → topSymbol P (l.map (ρ g)) = ρ g (topSymbol P l)) ↔
      ∀ g, conjugateOp ρ g P - P ∈ lowerOrder K S j := by
  constructor
  · intro h g
    rw [← symbol_kernel (Submodule.sub_mem _ (conjugateOp_order ρ g hP) hP), map_sub,
      sub_eq_zero]
    funext l
    change topSymbol (conjugateOp ρ g P) l.val = topSymbol P l.val
    rw [conjugateOp_symbol, h _ _ l.property, action_cancel]
  · intro h g l hl
    have he := (symbol_kernel (Submodule.sub_mem _ (conjugateOp_order ρ g⁻¹ hP) hP)).mpr (h g⁻¹)
    rw [map_sub, sub_eq_zero] at he
    have hw : topSymbol (conjugateOp ρ g⁻¹ P) l = topSymbol P l := congrFun he ⟨l,hl⟩
    rw [conjugateOp_symbol, inv_inv] at hw
    rw [← hw, action_cancel]

end Action

section Average
variable [Field K] [CharZero K] [Algebra K S] [Fintype G] (ρ : G →* (S →ₐ[K] S))

/-- Reynolds projection on ambient endomorphisms. -/
def averageOp (P : Module.End K S) : Module.End K S :=
  (Fintype.card G : K)⁻¹ • ∑ g, conjugateOp ρ g P

omit [CharZero K] in
theorem averageOp_order {P : Module.End K S} {j : ℕ} (hP : P ∈ diffOrder K S j) :
    averageOp ρ P ∈ diffOrder K S j :=
  Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun g _ => conjugateOp_order ρ g hP)

omit [CharZero K] in
theorem averageOp_fixed (P : Module.End K S) (g : G) :
    conjugateOp ρ g (averageOp ρ P) = averageOp ρ P := by
  rw [averageOp, map_smul, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => conjugateOp_mul ρ g h P)

omit [CharZero K] in
theorem averageOp_commutes (P : Module.End K S) (g : G) (a : S) :
    averageOp ρ P (ρ g a) = ρ g (averageOp ρ P a) := by
  have h := LinearMap.congr_fun (averageOp_fixed ρ P g) (ρ g a)
  rw [conjugateOp_apply, action_cancel'] at h
  exact h.symm

theorem averageOp_mod_lower {P : Module.End K S} {j : ℕ}
    (h : ∀ g, conjugateOp ρ g P - P ∈ lowerOrder K S j) :
    averageOp ρ P - P ∈ lowerOrder K S j := by
  have hm := (lowerOrder K S j).smul_of_tower_mem (Fintype.card G : K)⁻¹
    ((lowerOrder K S j).sum_mem (t := Finset.univ) fun g _ => h g)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
    ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hm
  exact hm

/-- A conjugation-invariant class in the ambient associated graded module
has a commuting representative. -/
theorem invariant_class_lift {P : Module.End K S} {j : ℕ} (hP : P ∈ diffOrder K S j)
    (h : ∀ g, conjugateOp ρ g P - P ∈ lowerOrder K S j) :
    ∃ Q ∈ diffOrder K S j, Q - P ∈ lowerOrder K S j ∧
      ∀ g a, Q (ρ g a) = ρ g (Q a) :=
  ⟨averageOp ρ P, averageOp_order ρ hP, averageOp_mod_lower ρ h, averageOp_commutes ρ P⟩

/-- An invariant actual principal symbol has a commuting representative.
The formula uses all slots of the symmetric symbol and includes order zero. -/
theorem invariant_principal_lift {j : ℕ} (s : {l : List S // l.length = j} → S)
    (hs : s ∈ symbols K S j)
    (hinv : ∀ g (l : {l : List S // l.length = j}),
      s ⟨l.val.map (ρ g), (List.length_map _).trans l.property⟩ = ρ g (s l)) :
    ∃ Q ∈ diffOrder K S j, symbolMap K S j Q = s ∧ ∀ g a, Q (ρ g a) = ρ g (Q a) := by
  obtain ⟨P,hP,rfl⟩ := hs
  obtain ⟨Q,hQ,he,hf⟩ := invariant_class_lift ρ hP
    ((invariant_symbol_iff ρ hP).mp (fun g l hl => hinv g ⟨l,hl⟩))
  have ht := (symbol_kernel (Submodule.sub_mem _ hQ hP)).mpr he
  rw [map_sub, sub_eq_zero] at ht
  exact ⟨Q,hQ,ht,hf⟩

/-- Explicit descent of a representative through the fixed subalgebra.
The last equality is an equality in the original coefficient ring. -/
theorem invariant_representative_restricts {P : Module.End K S} {j : ℕ}
    (hP : P ∈ diffOrder K S j)
    (hinv : ∀ g (l : List S), l.length = j → topSymbol P (l.map (ρ g)) = ρ g (topSymbol P l)) :
    ∃ Q ∈ diffOrder K S j, Q - P ∈ lowerOrder K S j ∧
      (∀ g a, Q (ρ g a) = ρ g (Q a)) ∧
      ∃ D : Module.End K (fixedRing ρ), ∀ a : fixedRing ρ, Q a.val = (D a).val := by
  obtain ⟨Q,hQ,he,hf⟩ := invariant_class_lift ρ hP ((invariant_symbol_iff ρ hP).mp hinv)
  exact ⟨Q,hQ,he,hf,exists_restriction ρ Q hf⟩

end Average

section Diagonal
variable [Field K] [CharZero K] [Algebra K S] [Fintype G] (ρ : G →* (S →ₐ[K] S))
    [IsDomain S] [CharZero S]

omit [Fintype G] [CharZero K] in
/-- In characteristic zero, testing the action only on diagonal symbols
already detects conjugation invariance modulo lower order. -/
theorem invariant_diagonal_iff {j : ℕ} {P : Module.End K S} (hP : P ∈ diffOrder K S j) :
    (∀ g a, diagonalMap K S j P (ρ g a) = ρ g (diagonalMap K S j P a)) ↔
      ∀ g, conjugateOp ρ g P - P ∈ lowerOrder K S j := by
  constructor
  · intro h g
    apply (diagonal_kernel (Submodule.sub_mem _ (conjugateOp_order ρ g hP) hP)).mp
    intro r
    change diagonalMap K S j (conjugateOp ρ g P - P) r = 0
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    change topSymbol (conjugateOp ρ g P) (List.replicate j r) = _
    rw [conjugateOp_symbol, List.map_replicate]
    exact (congrArg (ρ g) (h g⁻¹ r)).trans (action_cancel ρ g _)
  · intro h g r
    have hw := (invariant_symbol_iff ρ hP).mpr h g (List.replicate j r)
      (List.length_replicate ..)
    rw [List.map_replicate] at hw
    exact hw

theorem invariant_diagonal_lift {j : ℕ} (s : S → S)
    (hs : s ∈ (diffOrder K S j).map (diagonalMap K S j))
    (hinv : ∀ g r, s (ρ g r) = ρ g (s r)) :
    ∃ Q ∈ diffOrder K S j, diagonalMap K S j Q = s ∧ ∀ g a, Q (ρ g a) = ρ g (Q a) := by
  obtain ⟨P,hP,rfl⟩ := hs
  obtain ⟨Q,hQ,he,hf⟩ := invariant_class_lift ρ hP ((invariant_diagonal_iff ρ hP).mp hinv)
  refine ⟨Q,hQ,?_,hf⟩
  have ht := (diagonal_kernel (Submodule.sub_mem _ hQ hP)).mpr he
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact funext ht

end Diagonal

section Cotangent

open MvPolynomial
variable {F σ : Type*} [Field F] [Fintype σ]
local notation "A" => MvPolynomial σ F
variable (ρ : G →* (MvPolynomial σ F →ₐ[F] MvPolynomial σ F))

/-- Polynomial change of the symbol variables by the inverse Jacobian,
together with the given action on the polynomial coefficients. -/
def symbolSubstitution (g : G) : MvPolynomial σ A →+* MvPolynomial σ A :=
  eval₂Hom (C.comp (ρ g).toRingHom)
    (fun i => ∑ m, X m * C (ρ g (pderiv i (ρ g⁻¹ (X m)))))

private theorem conjugate_gradient (g : G) (i : σ) (r : A) :
    ρ g (pderiv i (ρ g⁻¹ r)) = ∑ m, pderiv m r * ρ g (pderiv i (ρ g⁻¹ (X m))) := by
  let T := conjugateOp ρ g (pderiv i).toLinearMap
  have ht (a b : A) : T (a*b) = a • T b + b • T a := by
    change ρ g (pderiv i (ρ g⁻¹ (a*b))) =
      a • ρ g (pderiv i (ρ g⁻¹ b)) + b • ρ g (pderiv i (ρ g⁻¹ a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, action_cancel]
  exact polynomial_frame F σ (Derivation.mk' T ht) r

theorem symbolSubstitution_eval (g : G) (p : MvPolynomial σ A) (r : A) :
    evalGradient F σ (symbolSubstitution ρ g p) r = ρ g (evalGradient F σ p (ρ g⁻¹ r)) := by
  rw [evalGradient_apply, evalGradient_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [symbolSubstitution, eval₂Hom_C, RingHom.comp_apply, eval_C, eval_C]
    rfl
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, map_mul, map_mul (ρ g), eval_X, symbolSubstitution, eval₂Hom_X',
      map_sum, conjugate_gradient ρ g i]
    simp only [map_mul, eval_C, eval_X]

variable [CharZero F]

/-- The concrete inverse-Jacobian substitution is equivalent to checking
equivariance after evaluation on gradients. -/
theorem symbolSubstitution_fixed_iff (p : MvPolynomial σ A) :
    (∀ g, symbolSubstitution ρ g p = p) ↔
    (∀ g r, evalGradient F σ p (ρ g r) = ρ g (evalGradient F σ p r)) := by
  constructor
  · intro h g r
    have he := symbolSubstitution_eval ρ g p (ρ g r)
    rwa [h g, action_cancel'] at he
  · intro h g
    apply evalGradient_injective F σ
    funext r
    rw [symbolSubstitution_eval, h, action_cancel]

theorem symbolSubstitution_one (p : MvPolynomial σ A) :
    symbolSubstitution ρ 1 p = p := by
  apply evalGradient_injective F σ
  funext r
  rw [symbolSubstitution_eval, inv_one, map_one, AlgHom.one_apply, AlgHom.one_apply]

theorem symbolSubstitution_mul (g h : G) (p : MvPolynomial σ A) :
    symbolSubstitution ρ (g*h) p = symbolSubstitution ρ g (symbolSubstitution ρ h p) := by
  apply evalGradient_injective F σ
  funext r
  simp only [symbolSubstitution_eval, mul_inv_rev, map_mul, AlgHom.mul_apply]

/-- Fixed homogeneous symbols for the explicit change of variables have
commuting operator representatives. There is no additional hypothesis on
the existence of an ambient differential operator. -/
theorem fixed_polynomial_lift [Fintype G] {j : ℕ} {p : MvPolynomial σ A}
    (hp : p ∈ homogeneousSubmodule σ A j) (hf : ∀ g, symbolSubstitution ρ g p = p) :
    ∃ P ∈ diffOrder F A j, diagonalMap F A j P = evalGradient F σ p ∧
      ∀ g r, P (ρ g r) = ρ g (P r) := by
  refine invariant_diagonal_lift ρ _ ?_ ((symbolSubstitution_fixed_iff ρ p).mp hf)
  rw [polynomial_symbol_image]
  exact ⟨p,hp,rfl⟩

omit [CharZero F] in
/-- The change of symbol variables realizes the conjugation of operators on
the associated graded algebra. -/
theorem conjugateOp_gradient (g : G) {j : ℕ} {p : MvPolynomial σ A}
    {P : Module.End F A} (h : diagonalMap F A j P = evalGradient F σ p) :
    diagonalMap F A j (conjugateOp ρ g P) = evalGradient F σ (symbolSubstitution ρ g p) := by
  funext r
  change topSymbol (conjugateOp ρ g P) _ = _
  rw [conjugateOp_symbol, List.map_replicate, symbolSubstitution_eval, ← h]
  rfl

theorem symbolSubstitution_homogeneous (g : G) {j : ℕ} {p : MvPolynomial σ A}
    (hp : p ∈ homogeneousSubmodule σ A j) :
    symbolSubstitution ρ g p ∈ homogeneousSubmodule σ A j := by
  have he : evalGradient F σ p ∈ (diffOrder F A j).map (diagonalMap F A j) := by
    rw [polynomial_symbol_image]
    exact ⟨p,hp,rfl⟩
  obtain ⟨P,hP,h⟩ := he
  have hs : evalGradient F σ (symbolSubstitution ρ g p) ∈
      (diffOrder F A j).map (diagonalMap F A j) :=
    ⟨_,conjugateOp_order ρ g hP,conjugateOp_gradient ρ g h⟩
  rw [polynomial_symbol_image] at hs
  obtain ⟨q,hq,heq⟩ := hs
  rwa [← evalGradient_injective F σ heq]

/-- Fixedness is necessary and sufficient for equivariant quantization
of the homogeneous polynomial symbol. -/
theorem fixed_polynomial_iff [Fintype G] {j : ℕ} {p : MvPolynomial σ A}
    (hp : p ∈ homogeneousSubmodule σ A j) :
    (∀ g, symbolSubstitution ρ g p = p) ↔
    ∃ P ∈ diffOrder F A j, diagonalMap F A j P = evalGradient F σ p ∧
      ∀ g r, P (ρ g r) = ρ g (P r) := by
  refine ⟨fixed_polynomial_lift ρ hp, ?_⟩
  rintro ⟨P,_,h,hc⟩ g
  have he : conjugateOp ρ g P = P := by
    apply LinearMap.ext
    intro r
    rw [conjugateOp_apply, hc, action_cancel]
  apply evalGradient_injective F σ
  rw [← conjugateOp_gradient ρ g h, he, h]

end Cotangent
end Nakai
