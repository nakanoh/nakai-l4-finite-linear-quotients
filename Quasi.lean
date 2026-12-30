module
public import Minimal
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! Cubic progressions characterize the least positive quasi-period. -/
@[expose] public section
noncomputable section
namespace Nakai.Series
open PowerSeries

def CubicStep (k L : ℕ) : Prop :=
  ∀ r : ℕ, ∃ a b c d : ℚ, ∀ n : ℕ, lengthCoeff k (r+n*L) =
    a*n^3 + b*n^2 + c*n + d

theorem cubic_step_den {k L : ℕ} (h : CubicStep k L) : Step k L := by
  let F := series k * (1-X^L)^4
  refine ⟨4, trunc (4*L) F, ?_⟩
  ext n
  change coeff n F = coeff n (↑(trunc (4*L) F) : ℚ⟦X⟧)
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  rename_i hn
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
  subst n
  obtain ⟨a,b,c,d,hp⟩ := h r
  have e0 := hp 0
  have e1 := hp 1
  have e2 := hp 2
  have e3 := hp 3
  have e4 := hp 4
  norm_num [lengthCoeff] at e0 e1 e2 e3 e4
  have ex : F = series k - 4*(series k*X^L) + 6*(series k*X^(2*L))
      - 4*(series k*X^(3*L)) + series k*X^(4*L) := by
    unfold F
    rw [Nat.mul_comm 2, Nat.mul_comm 3, Nat.mul_comm 4, pow_mul, pow_mul, pow_mul]
    ring
  rw [ex, map_add, map_sub, map_add, map_sub, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow',
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show 4*L+r-L = r+3*L by omega, show 4*L+r-2*L = r+2*L by omega,
      show 4*L+r-3*L = r+L by omega, show 4*L+r-4*L = r by omega, Nat.add_comm (4*L)]
  linarith only [e0,e1,e2,e3,e4]

theorem least_cubic_step {k : ℕ} (hk : 2 ≤ k) :
    IsLeast {L : ℕ | 0 < L ∧ CubicStep k L} (Nat.lcm 4 (2*k)) := by
  refine ⟨⟨Nat.lcm_pos (by decide) (by omega), ?_⟩, ?_⟩
  · intro r
    obtain ⟨b,c,d,h⟩ := cubic hk r
    exact ⟨_,b,c,d,h⟩
  · intro L h
    exact Nat.le_of_dvd h.1 ((minimal_step hk).2 _ (cubic_step_den h.2))

end Nakai.Series
