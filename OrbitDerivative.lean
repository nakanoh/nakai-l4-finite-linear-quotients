module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring

/-!
# Restriction of derivations to invariants is faithful

Use the product over the set of distinct translates. The resulting simple
root has nonzero derivative even when the characteristic divides the group
order or the stabilizer is nontrivial.
-/

@[expose] public section
namespace Nakai
open Polynomial

variable {K S G : Type*} [CommRing K] [CommRing S] [Algebra K S]

private theorem derivation_eval (D : Derivation K S S) (p : S[X]) (x : S)
    (hc : ∀ i, D (p.coeff i) = 0) :
    D (p.eval x) = p.derivative.eval x * D x := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval,
    Polynomial.sum_def, Polynomial.sum_def, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.leibniz, D.leibniz_pow, hc, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

variable [Group G] [Fintype G]

private theorem orbit_simple_root [IsDomain S] (ρ : G →* (S →ₐ[K] S)) (x : S) :
    ∃ p : S[X], (∀ i g, ρ g (p.coeff i) = p.coeff i) ∧
      p.eval x = 0 ∧ p.derivative.eval x ≠ 0 := by
  classical
  let A := Finset.univ.image (fun g => ρ g x)
  let P := ∏ a ∈ A, (X - C a)
  have hx : x ∈ A := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [map_one, AlgHom.one_apply]⟩
  have hact (g : G) : ∀ a ∈ A, ρ g a ∈ A := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨g*b, Finset.mem_univ _, by rw [map_mul, AlgHom.mul_apply]⟩
  have hm (g : G) : P.map (ρ g).toRingHom = P := by
    unfold P
    rw [Polynomial.map_prod]
    refine Finset.prod_nbij' (ρ g) (ρ g⁻¹) (hact g) (hact g⁻¹) ?_ ?_ ?_
    · intro a _
      rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgHom.one_apply]
    · intro a _
      rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgHom.one_apply]
    · intro a _
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
  have hc (i : ℕ) (g : G) : ρ g (P.coeff i) = P.coeff i := by
    change (ρ g).toRingHom (P.coeff i) = _
    rw [← Polynomial.coeff_map, hm]
  refine ⟨P,hc,?_⟩
  unfold P
  rw [← Finset.mul_prod_erase _ _ hx]
  constructor
  · simp
  · rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm

/-- A derivation of a domain is determined by its restriction to the fixed
elements of any finite group of algebra endomorphisms. -/
theorem fixed_derivation_zero {K S G : Type*} [CommRing K] [CommRing S] [IsDomain S]
    [Algebra K S] [Group G] [Fintype G] (ρ : G →* (S →ₐ[K] S))
    (D : Derivation K S S) (h : ∀ a : S, (∀ g, ρ g a = a) → D a = 0) : D = 0 := by
  apply Derivation.ext
  intro x
  obtain ⟨p,hc,hr,hn⟩ := orbit_simple_root ρ x
  have he := derivation_eval D p x (fun i => h _ (hc i))
  rw [hr, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn

end Nakai
