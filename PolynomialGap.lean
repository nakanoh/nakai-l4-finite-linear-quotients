module
public import Hilbert
public import Mathlib.Algebra.Ring.GeomSum

/-! Polynomiality in the coefficient degree after taking the difference.
Both poles at s = 0 and s = t are removed before any specialization. -/
@[expose] public section
noncomputable section
namespace Nakai.Series
open PowerSeries

variable {R : Type*} [CommRing R]

def cutNum (x y v D : R) : R :=
  D*(-x^3*y^6*v - x^3*y^3 + x^2*y^7*v - x^2*y^6 - x^2*y^3*v + x^2*y^2 + y^5*v + y^2)
    + x^2*y^2 + x*y^3 + y^4 + v^2*(-x^2*y^6 - x*y^3 - y^4)
    + v*(x^2*y^5 - x^2*y^3 - x*y^4 + x*y^2 - y^5 + y^3)

def cutDen (x y u b : R) : R := (1-b)*(1-y^4)*(1-u*y)*(1-x*y)*(1-x^3*y)

theorem split_num (x y u v D : R) (hd : (x-y)*D = u-v) :
    reducedNum x y (x*u) (y*v) = x*(x-y)*cutNum x y v D := by
  have hu : u = v + (x-y)*D := by rw [hd]; ring
  rw [hu]
  unfold reducedNum cutNum
  ring

theorem split_den (x y u b : R) :
    reducedDen x y (x*u) b = x*(x-y)*cutDen x y u b := by
  unfold reducedDen cutDen
  ring

def cut (k : ℕ) := cutDen s t (s^(2*k-1)) (t^(2*k))
def divdiff (k : ℕ) : BiSeries :=
  ∑ i ∈ Finset.range (2*k-1), s^i * t^(2*k-1-1-i)

def polynomialGap (k : ℕ) : BiSeries :=
  cutNum s t (t^(2*k-1)) (divdiff k) * invOfUnit (cut k) 1

theorem polynomial_identity {k : ℕ} (hk : 2 ≤ k) : HilbertIdentity k (polynomialGap k) := by
  have hp (r : BiSeries) : r^(2*k) = r*r^(2*k-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hc : constantCoeff (cut k) = ↑(1 : (Polynomial ℚ)ˣ) := by
    simp [cut, cutDen, t, show 2*k ≠ 0 by omega]
  have hd : (s-t)*divdiff k = s^(2*k-1)-t^(2*k-1) := by
    rw [mul_comm, divdiff]
    exact geom_sum₂_mul s t (2*k-1)
  unfold HilbertIdentity
  rw [eliminate, mul_left_comm (polynomialGap k)]
  congr 1
  rw [hp s, split_den, hp t, split_num _ _ _ _ _ hd, ← hp t, mul_left_comm,
    polynomialGap, ← cut, mul_assoc _ (invOfUnit (cut k) 1), invOfUnit_mul _ _ hc, mul_one]

theorem unique_hilbert {k : ℕ} (hk : 2 ≤ k) (Q : BiSeries) :
    HilbertIdentity k Q ↔ Q = polynomialGap k := by
  have hr : reducedDen s t (s^(2*k)) (t^(2*k)) ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    simp [reducedDen, s, t, show 2*k ≠ 0 by omega, Polynomial.X_ne_zero] at he
  unfold HilbertIdentity
  rw [← show polynomialGap k * _ = _ from polynomial_identity hk]
  exact mul_left_inj' (mul_ne_zero (cancel_nonzero hk) hr)

theorem polynomial_gap_lengths {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    (coeff j (polynomialGap k)).eval 1 = lengthCoeff k j :=
  all_lengths hk _ (polynomial_identity hk) j

end Nakai.Series
