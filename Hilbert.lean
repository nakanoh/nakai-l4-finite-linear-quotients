module
public import Quasi

/-! Bigraded differences with coefficient-finite slices. The condition on the
Hilbert series is stated as a polynomial identity before cancellation. -/
@[expose] public section
noncomputable section
namespace Nakai.Series
open PowerSeries
abbrev BiSeries := PowerSeries (Polynomial ℚ)
def s : BiSeries := C Polynomial.X
def t : BiSeries := X

def HilbertIdentity (k : ℕ) (Q : BiSeries) : Prop :=
  Q * (cancelled s t (s^(2*k)) * reducedDen s t (s^(2*k)) (t^(2*k))) =
    gapNum s t (s^(2*k)) (t^(2*k))

theorem cancel_nonzero {k : ℕ} (hk : 2 ≤ k) : cancelled s t (s^(2*k)) ≠ 0 := by
  have hn (n : ℕ) (hn : 0 < n) : (1 - Polynomial.X^n : Polynomial ℚ) ≠ 0 := by
    intro he
    have h := congrArg (Polynomial.eval 0) he
    simp [hn.ne'] at h
  intro he
  have h := congrArg constantCoeff he
  simp only [cancelled, s, t, map_sub, map_mul, map_one, map_pow, map_ofNat, map_zero,
    constantCoeff_X, constantCoeff_C, sub_zero] at h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Polynomial.X_ne_zero)
    (hn 4 (by decide))) (hn _ (by omega)) h

theorem hilbert_specialization {k : ℕ} (hk : 2 ≤ k) (Q : BiSeries)
    (h : HilbertIdentity k Q) :
    PowerSeries.map (Polynomial.evalRingHom (1:ℚ)) Q = series k := by
  apply specialize (by omega : 0 < k) s t Q _ _ _ (cancel_nonzero hk) h
  · rw [s, map_C, show Polynomial.evalRingHom (1:ℚ) Polynomial.X = 1 from Polynomial.eval_X,
      map_one]
  · exact map_X _

theorem all_lengths {k : ℕ} (hk : 2 ≤ k) (Q : BiSeries)
    (h : HilbertIdentity k Q) (j : ℕ) :
    (coeff j Q).eval 1 = lengthCoeff k j := by
  have hs := hilbert_specialization hk Q h
  rw [lengthCoeff, ← hs, coeff_map]
  rfl

theorem separate {k l : ℕ} (hk : 2 ≤ k) (hkl : k < l)
    (Q R : BiSeries) (h : HilbertIdentity k Q) (g : HilbertIdentity l R) :
    (∀ j ≤ 2*k, (coeff j Q).eval 1 = (coeff j R).eval 1) ∧
    (coeff (2*k+1) R).eval 1 - (coeff (2*k+1) Q).eval 1 = 1 := by
  simp only [all_lengths hk Q h, all_lengths (by omega : 2 ≤ l) R g]
  exact first_difference hk hkl

end Nakai.Series
