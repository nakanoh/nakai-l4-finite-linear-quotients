module
public import Elimination
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.Linarith

/-! Section 8.3. Rational expressions are interpreted by unit denominators in ℚ⟦X⟧. -/
@[expose] public section
noncomputable section
open PowerSeries
namespace Nakai.Series

def base : ℚ⟦X⟧ := baseNum X * (baseDen X)⁻¹
def kernelSeries (k : ℕ) : ℚ⟦X⟧ := (corrDen X (X^(2*k)))⁻¹
def series (k : ℕ) : ℚ⟦X⟧ := base - X^(2*k+1) * kernelSeries k
def lengthCoeff (k j : ℕ) : ℚ := coeff j (series k)

theorem base_eq : base * baseDen X = baseNum X := by
  rw [base, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  simp [baseDen]

theorem kernel_constant {k : ℕ} (hk : 0 < k) : constantCoeff (kernelSeries k) = 1 := by
  simp [kernelSeries, corrDen, hk.ne']

theorem kernel_eq {k : ℕ} (hk : 0 < k) :
    kernelSeries k * corrDen X (X^(2*k)) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp [corrDen, hk.ne']

theorem rational_eq {k : ℕ} (hk : 0 < k) :
    series k * reducedDen 1 X 1 (X^(2*k)) = reducedNum 1 X 1 (X^(2*k)) := by
  rw [series, sub_mul, specialize_num]
  congr 1
  · rw [specialize_den, ← mul_assoc, base_eq]
  · rw [specialize_corr, mul_assoc, ← mul_assoc (kernelSeries k), kernel_eq hk, one_mul,
      pow_succ, mul_comm X]

theorem rational_unique {k : ℕ} (hk : 0 < k) (f : ℚ⟦X⟧) :
    f * reducedDen 1 X 1 (X^(2*k)) = reducedNum 1 X 1 (X^(2*k)) ↔ f = series k := by
  rw [← rational_eq hk]
  apply mul_left_inj'
  intro h
  have h' := congrArg constantCoeff h
  simp [reducedDen, hk.ne'] at h'

/-- Any bigraded difference having the indicated cleared Hilbert formula
and admitting this specialization has precisely the coefficients in (7). -/
theorem specialize {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} (hk : 0 < k)
    (s t Q : R) (φ : R →+* ℚ⟦X⟧) (hs : φ s = 1) (ht : φ t = X)
    (hn : cancelled s t (s^(2*k)) ≠ 0)
    (h : Q * (cancelled s t (s^(2*k)) * reducedDen s t (s^(2*k)) (t^(2*k))) =
      gapNum s t (s^(2*k)) (t^(2*k))) :
    φ Q = series k := by
  rw [eliminate, mul_left_comm Q] at h
  have h' := congrArg φ (mul_left_cancel₀ hn h)
  apply (rational_unique hk _).mp
  simpa only [reducedDen, reducedNum, map_mul, map_one, map_pow, map_sub, map_add, map_neg,
    map_ofNat, hs, ht, one_pow] using h'

theorem early (k j : ℕ) (h : j ≤ 2*k) : lengthCoeff k j = coeff j base := by
  rw [lengthCoeff, series, map_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]

theorem first_difference {k l : ℕ} (hk : 2 ≤ k) (hkl : k < l) :
    (∀ j ≤ 2*k, lengthCoeff k j = lengthCoeff l j) ∧
      lengthCoeff l (2*k+1) - lengthCoeff k (2*k+1) = 1 := by
  constructor
  · intro j hj
    rw [early _ _ hj, early l j (by omega)]
  · rw [early l _ (by omega), lengthCoeff, series, map_sub, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, kernel_constant (by omega), sub_sub_cancel]

end Nakai.Series
