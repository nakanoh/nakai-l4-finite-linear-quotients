module
public import Diagonal
public import Residue
public import Mathlib.Tactic.LinearCombination

/-! Evaluate the diagonal part of the group trace without assuming a character formula. -/
@[expose] public section
noncomputable section
namespace Nakai.Count

theorem L_symm (d : ℕ) (v w : Deg) : L d v w = L d w v := by
  let swap : {p : ℕ × ℕ // p.1 ≡ p.2 [MOD d]} → {p : ℕ × ℕ // p.1 ≡ p.2 [MOD d]} :=
    fun a => ⟨a.val.swap, Nat.ModEq.symm a.property⟩
  apply H_congr swap (Function.Involutive.bijective (show Function.Involutive swap from fun _ => rfl))
  intro a
  simp [times, swap, add_comm]

theorem diagonal_sum (k : ℕ) :
    (x-y)^2 * diagonalCount k =
      x^2 * L (2*k) ex ex - 2*x*y*L (2*k) ex ey + y^2*L (2*k) ey ey := by
  rw [diagonal_eq, sq (x-y), mul_assoc, split_row _ lf_grid, exchange, exchange]
  have h (v : Deg) (hv : 0 < v.1+v.2) :
      (x-y) * H (rowDeg (matchOne (2*k)) (axis v)) =
        x * L (2*k) ex v - y * L (2*k) ey v := split_row _ (lf_axis _ hv)
  have hx := h ex (by decide)
  rw [L_symm _ ey ex] at hx
  linear_combination x * hx - y * h ey (by decide)

private theorem equal_axes {d : ℕ} (hd : 0 < d) (v : Deg) (h : 0 < v.1+v.2)
    (hn : 1 - weight v ^ d ≠ 0) :
    L d v v * ((1-weight v ^ 2)*(1-weight v ^ d)) = 1 + weight v ^ d := by
  apply mul_right_cancel₀ hn
  rw [mul_assoc, sq, L_identity hd _ _ h h, mul_pow]
  ring

theorem diag_x {d : ℕ} (hd : 0 < d) :
    L d ex ex * ((1-x^2)*(1-x^d)) = 1+x^d := by
  have hn : 1 - weight ex ^ d ≠ 0 := by
    intro h
    rw [weight_ex] at h
    have he := congrArg (fun r : R => PowerSeries.constantCoeff (PowerSeries.constantCoeff r)) h
    simp [x,hd.ne'] at he
  simpa only [weight_ex] using equal_axes hd ex (by decide) hn

theorem diag_y {d : ℕ} (hd : 0 < d) :
    L d ey ey * ((1-y^2)*(1-y^d)) = 1+y^d := by
  have hn : 1 - weight ey ^ d ≠ 0 := by
    intro h
    rw [weight_ey] at h
    have he := congrArg PowerSeries.constantCoeff h
    simp [y,hd.ne'] at he
  simpa only [weight_ey] using equal_axes hd ey (by decide) hn

theorem diag_xy {d : ℕ} (hd : 0 < d) :
    L d ex ey * ((1-x*y)*(1-x^d)*(1-y^d)) = 1-x^d*y^d := by
  simpa only [weight_ex, weight_ey, mul_pow] using L_identity hd ex ey (by decide) (by decide)

def traceDen {A : Type*} [CommRing A] (s t a b : A) : A :=
  2*(s-t)^2*(1-s^4)*(1-t^4)*(1-a)*(1-b)*(1-s*t)

set_option maxHeartbeats 4000000 in
private theorem trace_algebra {A : Type*} [CommRing A] (s t a b U D r m n : A)
    (hr : r*((1-s^2)*(1-a)) = 1+a)
    (hm : m*((1-s*t)*(1-a)*(1-b)) = 1-a*b)
    (hn : n*((1-t^2)*(1-b)) = 1+b)
    (hD : (s-t)^2 * D = s^2*r - 2*s*t*m + t^2*n)
    (hU : (2*U-D)*((1+s^2)*(1+t^2)) = 1) :
    U * traceDen s t a b = Series.traceNum s t a b := by
  unfold traceDen Series.traceNum
  linear_combination (s-t)^2*(1-s^2)*(1-t^2)*(1-a)*(1-b)*(1-s*t) * hU
    + (1-s^4)*(1-t^4)*(1-a)*(1-b)*(1-s*t) * hD
    + s^2*(1+s^2)*(1-t^4)*(1-b)*(1-s*t) * hr
    - 2*s*t*(1-s^4)*(1-t^4) * hm
    + t^2*(1+t^2)*(1-s^4)*(1-a)*(1-s*t) * hn

theorem trace_series (k : ℕ) (hk : 0 < k) (U : R)
    (hU : (2*U-diagonalCount k)*((1+x^2)*(1+y^2)) = 1) :
    U * traceDen x y (x^(2*k)) (y^(2*k)) =
      Series.traceNum x y (x^(2*k)) (y^(2*k)) :=
  trace_algebra _ _ _ _ U _ _ _ _ (diag_x (by omega)) (diag_xy (by omega))
    (diag_y (by omega)) (diagonal_sum k) hU

end Nakai.Count
