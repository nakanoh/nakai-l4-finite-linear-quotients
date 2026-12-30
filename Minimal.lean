module
public import Period
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Exact order of the least uniform step denominator. -/
@[expose] public section
noncomputable section
namespace Nakai.Series
open Polynomial
local notation "T" => (PowerSeries.X : PowerSeries ℚ)

/-- A denominator with arbitrary multiplicity and a polynomial numerator. -/
def Step (k L : ℕ) : Prop :=
  ∃ (m : ℕ) (p : ℚ[X]), series k * (1-T^L)^m = coeToPowerSeries.ringHom p

theorem lcm_step {k : ℕ} (hk : 2 ≤ k) : Step k (Nat.lcm 4 (2*k)) := by
  refine ⟨4, numerator X k (Nat.lcm 4 (2*k)), ?_⟩
  rw [uniform_den hk (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)]
  simp only [numerator, block, baseNum, map_sub, map_mul, map_pow, map_add, map_ofNat, map_sum,
    show coeToPowerSeries.ringHom (X : ℚ[X]) = T from coe_X]

local notation "K" => AlgebraicClosure ℚ

theorem pole_dvd {k L d : ℕ} (h : Step k L) (p q : ℚ[X])
    (hpq : series k * coeToPowerSeries.ringHom q = coeToPowerSeries.ringHom p)
    {z : K} (hz : IsPrimitiveRoot z d)
    (hp : aeval z p ≠ 0) (hq : aeval z q = 0) : d ∣ L := by
  obtain ⟨m,r,hr⟩ := h
  have eq : p * (1-X^L)^m = r * q := by
    apply Polynomial.coe_injective ℚ
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    rw [map_mul, map_mul, map_pow, map_sub, map_one, map_pow,
      show coeToPowerSeries.ringHom (X : ℚ[X]) = T from coe_X, ← hpq, ← hr, mul_right_comm]
  apply (hz.pow_eq_one_iff_dvd L).mp
  by_contra hn
  have hv := congrArg (aeval z) eq
  rw [map_mul, map_mul, hq, mul_zero, map_pow, map_sub, map_one, map_pow, aeval_X] at hv
  exact mul_ne_zero hp (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hn))) hv

theorem detect {k L d : ℕ} (hk : 2 ≤ k) (h : Step k L) {z : K}
    (hz : IsPrimitiveRoot z d)
    (hn : reducedNum 1 z 1 (z^(2*k)) ≠ 0) (hd : reducedDen 1 z 1 (z^(2*k)) = 0) : d ∣ L := by
  apply pole_dvd h (reducedNum 1 X 1 (X^(2*k))) (reducedDen 1 X 1 (X^(2*k))) _ hz
  · simpa only [reducedNum, map_add, map_sub, map_mul, map_neg, map_pow, map_one, aeval_X]
      using hn
  · simpa only [reducedDen, map_sub, map_mul, map_pow, map_one, aeval_X] using hd
  · simpa only [reducedNum, reducedDen, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      show coeToPowerSeries.ringHom (X : ℚ[X]) = T from coe_X] using
      rational_eq (k := k) (by omega)

theorem detects_large {k L : ℕ} (hk : 2 < k) (h : Step k L) : 2*k ∣ L := by
  have hn : NeZero (2*k : ℕ) := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (2*k)
  have he := hz.pow_eq_one
  have h1 := sub_ne_zero.mpr (hz.ne_one (by omega)).symm
  have h4 := hz.pow_ne_one_of_pos_of_lt (l := 4) (by decide) (by omega)
  have hp : 1+z^2 ≠ 0 := by
    intro h0
    apply h4
    have h2 : z^2 = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    rw [show 4 = 2*2 from rfl, pow_mul, h2, neg_sq, one_pow]
  apply detect (by omega : 2 ≤ k) h hz
  · rw [specialize_num, he]
    simp [h1, hp, hz.ne_zero (by omega)]
  · simp [reducedDen, he]

private theorem fourth {z : K} (hz : IsPrimitiveRoot z 4) : z^2 = -1 := by
  have hs : (z^2)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  exact (sq_eq_one_iff.mp hs).resolve_left
    (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem detects_four {k L : ℕ} (hk : 2 ≤ k) (hn : ¬4 ∣ 2*k) (h : Step k L) : 4 ∣ L := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 4
  have hb : 1-z^(2*k) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (hz.pow_eq_one_iff_dvd _).mp hn))
  have h1 := sub_ne_zero.mpr (hz.ne_one (by decide)).symm
  have hn1 : z + 1 ≠ 0 := by
    intro hh
    have hh' := fourth hz
    rw [eq_neg_of_add_eq_zero_left hh] at hh'
    norm_num at hh'
  apply detect hk h hz
  · rw [specialize_num, fourth hz, add_neg_cancel, mul_zero, mul_zero, sub_zero]
    apply mul_ne_zero _ (mul_ne_zero h1 hb)
    have he : baseNum z = -(z + 1) := by
      rw [baseNum, pow_succ z 2, fourth hz]
      ring
    rw [he]
    exact neg_ne_zero.mpr hn1
  · simp [reducedDen, hz.pow_eq_one]


def quatNum {R : Type*} [CommRing R] (t : R) := t^2 * (t^4+2*t^3+4*t^2+5*t+3)
def quatDen {R : Type*} [CommRing R] (t : R) := (1-t)^4*(1+t)^2*(1+t^2)

theorem quaternion : series 2 * quatDen T = quatNum T := by
  have hn : (1-T)^2*(1+T^2) ≠ 0 := by
    intro h; simpa using congrArg PowerSeries.constantCoeff h
  apply mul_right_cancel₀ hn
  rw [mul_assoc, show quatDen T * ((1-T)^2*(1+T^2)) = reducedDen 1 T 1 (T^(2*2)) from by
    unfold quatDen reducedDen; ring, rational_eq (by decide)]
  unfold reducedNum quatNum
  ring

theorem detects_quaternion {L : ℕ} (h : Step 2 L) : 4 ∣ L := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 4
  apply pole_dvd h (quatNum X) (quatDen X) _ hz
  · simp only [quatNum, map_pow, map_mul, map_add, map_ofNat, aeval_X]
    rw [hz.pow_eq_one, pow_succ z 2, fourth hz]
    have he : 1 + 2*((-1:K)*z) + 4*(-1) + 5*z + 3 = 3*z := by ring
    rw [he]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (hz.ne_zero (by decide)))
  · simp [quatDen, fourth hz]
  · simpa only [quatNum, quatDen, map_pow, map_mul, map_sub, map_add, map_one, map_ofNat,
      show coeToPowerSeries.ringHom (X : ℚ[X]) = T from coe_X] using quaternion


/-- Least step of a denominator (1-X^L)^m with arbitrary polynomial numerator. -/
theorem minimal_step {k : ℕ} (hk : 2 ≤ k) :
    Step k (Nat.lcm 4 (2*k)) ∧ ∀ L, Step k L → Nat.lcm 4 (2*k) ∣ L := by
  refine ⟨lcm_step hk, ?_⟩
  intro L h
  rcases hk.eq_or_lt with he | ht
  · subst k
    exact Nat.lcm_dvd (detects_quaternion h) (detects_quaternion h)
  · have hd := detects_large ht h
    exact Nat.lcm_dvd (by
      by_cases h' : 4 ∣ 2*k
      · exact dvd_trans h' hd
      · exact detects_four hk h' h) hd

end Nakai.Series
