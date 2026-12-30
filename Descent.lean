module
public import Restriction
public import OrbitDerivative
public import Averaged

/-! Restriction to an invariant algebra and homogeneous symbols evaluated on gradients. -/
@[expose] public section
noncomputable section
namespace Nakai
variable {G S : Type*} [Group G] [Fintype G] [CommRing S] [IsDomain S]

section
variable {K : Type*} [CommRing K] [Algebra K S] (ρ : G →* (S →ₐ[K] S))

theorem fixed_detects : DetectsDerivations (fixedRing ρ).val := by
  exact fun d h => fixed_derivation_zero ρ d fun a ha => h ⟨a,ha⟩

/-- Restriction to the fixed algebra reflects every filtration bound,
including when the action contains reflections. -/
theorem fixed_strict {P : Module.End K S} {Q : Module.End K (fixedRing ρ)}
    {m : ℕ} (hP : P ∈ diffOrder K S m)
    (hr : ∀ a : fixedRing ρ, P a.val = (Q a).val) (j : ℕ) :
    P ∈ diffOrder K S j ↔ Q ∈ diffOrder K (fixedRing ρ) j :=
  Restricts.strict (e := (fixedRing ρ).val) hr (fixed_detects ρ) Subtype.val_injective hP j

/-- There can be at most one finite-order ambient extension. -/
theorem fixed_unique {P P' : Module.End K S} {Q : Module.End K (fixedRing ρ)}
    {m n : ℕ} (hP : P ∈ diffOrder K S m) (hP' : P' ∈ diffOrder K S n)
    (hr : ∀ a : fixedRing ρ, P a.val = (Q a).val)
    (hr' : ∀ a : fixedRing ρ, P' a.val = (Q a).val) : P = P' :=
  Restricts.unique (e := (fixedRing ρ).val) (Q := Q) hr (fixed_detects ρ)
    Subtype.val_injective hP hr' hP'

/-- Equivariance of a finite-order extension is automatic. -/
theorem fixed_commutes {P : Module.End K S} {Q : Module.End K (fixedRing ρ)}
    {m : ℕ} (hP : P ∈ diffOrder K S m) (hr : ∀ a : fixedRing ρ, P a.val = (Q a).val)
    (g : G) (a : S) : P (ρ g a) = ρ g (P a) := by
  have he : P = conjugateOp ρ g P := by
    apply fixed_unique ρ hP (conjugateOp_order ρ g hP) hr
    intro b
    rw [conjugateOp_apply, b.property, hr, (Q b).property]
  calc
    _ = conjugateOp ρ g P (ρ g a) := congrFun (congrArg DFunLike.coe he) _
    _ = _ := by rw [conjugateOp_apply, action_cancel']

end

theorem diagonal_sub {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    [IsDomain B] [CharZero B] {j : ℕ} {D E : Module.End K B}
    (hD : D ∈ diffOrder K B j) (hE : E ∈ diffOrder K B j) :
    D-E ∈ lowerOrder K B j ↔ ∀ a, diagonalMap K B j D a = diagonalMap K B j E a := by
  have ht := (diffOrder K B j).sub_mem hD hE
  rw [← diagonal_kernel ht]
  change (∀ a, diagonalMap K B j (D-E) a = 0) ↔ _
  simp only [map_sub, Pi.sub_apply, sub_eq_zero]

section
open MvPolynomial
variable {F σ : Type*} [Field F] [CharZero F] [Fintype σ]
variable (act : G →* ((MvPolynomial σ F) →ₐ[F] (MvPolynomial σ F)))

/-- The action on polynomial symbols via the invariant diagonal evaluations.
Injectivity of evaluation on gradients was proved in OperatorBridge. -/
def EquivariantGradient (p : MvPolynomial σ (MvPolynomial σ F)) : Prop :=
  ∀ (g : G) (r : (MvPolynomial σ F)), evalGradient F σ p (act g r) = act g (evalGradient F σ p r)

/-- Every equivariant homogeneous polynomial symbol descends to an operator
on the fixed algebra, with the correct value on each invariant gradient. -/
theorem polynomial_descent {j : ℕ} {p : MvPolynomial σ (MvPolynomial σ F)}
    (hp : p ∈ homogeneousSubmodule σ (MvPolynomial σ F) j) (he : EquivariantGradient act p) :
    ∃ P ∈ diffOrder F (MvPolynomial σ F) j, diagonalMap F (MvPolynomial σ F) j P = evalGradient F σ p ∧
      ∃ Q : Module.End F (fixedRing act), Q ∈ diffOrder F (fixedRing act) j ∧ Restricts (fixedRing act).val P Q := by
  have hi : evalGradient F σ p ∈ (diffOrder F (MvPolynomial σ F) j).map (diagonalMap F (MvPolynomial σ F) j) := by
    rw [polynomial_symbol_image]
    exact ⟨p,hp,rfl⟩
  obtain ⟨P,hP,hd⟩ := hi
  have hc (g : G) : conjugateOp act g P - P ∈ lowerOrder F (MvPolynomial σ F) j := by
    refine (diagonal_kernel ((diffOrder F (MvPolynomial σ F) j).sub_mem (conjugateOp_order act g hP) hP)).mp ?_
    intro r
    change diagonalMap F (MvPolynomial σ F) j (conjugateOp act g P - P) r = 0
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    change topSymbol (conjugateOp act g P) _ = _
    rw [conjugateOp_symbol, List.map_replicate]
    change act g (diagonalMap F (MvPolynomial σ F) j P _) = _
    rw [hd, he, action_cancel]
  obtain ⟨P',hp',hP',hcomm⟩ := invariant_class_lift act hP hc
  obtain ⟨Q,hq⟩ := exists_restriction act P' hcomm
  refine ⟨P',hp',?_,Q,(fixed_strict act hp' hq j).mp hp',hq⟩
  rw [← hd, ← sub_eq_zero, ← map_sub]
  exact funext ((diagonal_kernel ((diffOrder F (MvPolynomial σ F) j).sub_mem hp' hP)).mpr hP')

theorem fixed_gradient_injective {j : ℕ}
    {p q : MvPolynomial σ (MvPolynomial σ F)}
    (hp : p ∈ homogeneousSubmodule σ (MvPolynomial σ F) j)
    (hq : q ∈ homogeneousSubmodule σ (MvPolynomial σ F) j)
    (ep : EquivariantGradient act p) (eq : EquivariantGradient act q)
    (he : ∀ a : fixedRing act, evalGradient F σ p a.val = evalGradient F σ q a.val) :
    p = q := by
  obtain ⟨P,hP,hv,D,hD,hr⟩ := polynomial_descent act hp ep
  obtain ⟨Q,hQ,hw,E,hE,hs⟩ := polynomial_descent act hq eq
  have hd : D-E ∈ lowerOrder F (fixedRing act) j := by
    apply (diagonal_sub hD hE).mpr
    intro a
    apply (show Function.Injective (fixedRing act).val from Subtype.val_injective)
    change (fixedRing act).val (topSymbol D (List.replicate j a)) = (fixedRing act).val (topSymbol E (List.replicate j a))
    rw [← hr.top, ← hs.top, List.map_replicate]
    change diagonalMap F (MvPolynomial σ F) j P a.val = diagonalMap F (MvPolynomial σ F) j Q a.val
    rw [hv, hw, he]
  have hm : Restricts (fixedRing act).val (P-Q) (D-E) := by
    intro a
    rw [LinearMap.sub_apply, hr a, hs a, LinearMap.sub_apply, map_sub]
  have ht := (diffOrder F (MvPolynomial σ F) j).sub_mem hP hQ
  have hz := (diagonal_kernel ht).mpr (hm.lower (fixed_detects act) ht hd)
  apply evalGradient_injective F σ
  rw [← hv, ← hw, ← sub_eq_zero, ← map_sub]
  exact funext hz

/-- Matching a symbol on invariant gradients is necessary and sufficient
for lifting the leading part of the given operator. The polynomial is unique. -/
theorem fixed_principal_iff {j : ℕ} {D : Module.End F (fixedRing act)}
    (hD : D ∈ diffOrder F (fixedRing act) j) :
    (∃ P ∈ diffOrder F (MvPolynomial σ F) j,
      ∃ Q : Module.End F (fixedRing act), Restricts (fixedRing act).val P Q ∧
        D-Q ∈ lowerOrder F (fixedRing act) j) ↔
    (∃! p : MvPolynomial σ (MvPolynomial σ F),
      p ∈ homogeneousSubmodule σ (MvPolynomial σ F) j ∧
      (∀ g, symbolSubstitution act g p = p) ∧
      ∀ a : fixedRing act, evalGradient F σ p a.val =
        (diagonalMap F (fixedRing act) j D a).val) := by
  constructor
  · rintro ⟨P,hP,Q,hr,hlo⟩
    have hc := fixed_commutes act hP (Q := Q) hr
    have hi : diagonalMap F (MvPolynomial σ F) j P ∈
        (homogeneousSubmodule σ (MvPolynomial σ F) j).map (evalGradient F σ).toLinearMap := by
      rw [← polynomial_symbol_image]
      exact ⟨P,hP,rfl⟩
    obtain ⟨p,hp,hv⟩ := hi
    change evalGradient F σ p = diagonalMap F (MvPolynomial σ F) j P at hv
    have he : EquivariantGradient act p := by
      intro g r
      have ht : conjugateOp act g P = P := by
        apply LinearMap.ext; intro a
        rw [conjugateOp_apply, hc, action_cancel]
      have hu := conjugateOp_symbol act g P (List.replicate j (act g r))
      rw [ht, List.map_replicate, action_cancel'] at hu
      rw [hv]
      exact hu
    have hm (a : fixedRing act) : evalGradient F σ p a.val =
        (diagonalMap F (fixedRing act) j D a).val := by
      have hQ := hr.order Subtype.val_injective hP
      have hh := (diagonal_sub hD hQ).mp hlo a
      rw [hv, hh]
      have heq := hr.top (List.replicate j a)
      rw [List.map_replicate] at heq
      exact heq
    refine ⟨p,⟨hp,(symbolSubstitution_fixed_iff act p).mpr he,hm⟩,?_⟩
    rintro q ⟨hq,hf,hqv⟩
    exact fixed_gradient_injective act hq hp ((symbolSubstitution_fixed_iff act q).mp hf)
      he fun a => (hqv a).trans (hm a).symm
  · rintro ⟨p,⟨hp,he,hf⟩,_⟩
    obtain ⟨P,hP,hv,Q,hQ,hr⟩ := polynomial_descent act hp ((symbolSubstitution_fixed_iff act p).mp he)
    refine ⟨P,hP,Q,hr,(diagonal_sub hD hQ).mpr ?_⟩
    intro a
    apply Subtype.ext
    rw [← hf, ← hv]
    have heq := hr.top (List.replicate j a)
    rw [List.map_replicate] at heq
    exact heq

end
end Nakai
