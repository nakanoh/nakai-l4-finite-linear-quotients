module

public import TraceBasis
public import Diagonal

/-! The signed trace series on the balanced monomial basis of the binary dihedral action. -/

@[expose] public section
noncomputable section
namespace Nakai.Count
open PowerSeries

/-- Hilbert series of the invariant bihomogeneous polynomial functions. -/
def invSeries (ζ : ℂˣ) := encode (fun i j => Module.finrank ℂ (Dic.invariantPart ζ i j))

private theorem diag_card (i j n : ℕ) :
    Nat.card {a : ℕ × ℕ // (2*a.1, 2*a.2) = (i,j) ∧ (a.1+a.2)%2 = n} =
      if i%2 = 0 ∧ j%2 = 0 ∧ (i/2 + j/2)%2 = n then 1 else 0 := by
  split
  · rename_i h
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨(i/2,j/2), ?_⟩⟩⟩
    · rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩
      apply Subtype.ext
      simp only [Prod.mk.injEq] at ha hc ⊢
      omega
    · simp only [Prod.mk.injEq]; omega
  · rename_i h
    have : IsEmpty {a : ℕ × ℕ // (2*a.1, 2*a.2) = (i,j) ∧ (a.1+a.2)%2 = n} := by
      constructor
      rintro ⟨⟨a,b⟩,ha⟩
      simp only [Prod.mk.injEq] at ha
      omega
    exact Nat.card_eq_zero.mpr (Or.inl this)

private def anti (i j : ℕ) : ℚ :=
  (if i%2 = 0 ∧ j%2 = 0 ∧ (i/2 + j/2)%2 = 0 then 1 else 0) -
  (if i%2 = 0 ∧ j%2 = 0 ∧ (i/2 + j/2)%2 = 1 then 1 else 0)

private theorem anti_step (i j : ℕ) : anti (i+2) j + anti i j = 0 := by
  unfold anti
  simp only [show ((i+2)%2 = 0 ∧ j%2 = 0 ∧ ((i+2)/2+j/2)%2 = 0) ↔
         (i%2 = 0 ∧ j%2 = 0 ∧ (i/2+j/2)%2 = 1) by omega,
      show ((i+2)%2 = 0 ∧ j%2 = 0 ∧ ((i+2)/2+j/2)%2 = 1) ↔
         (i%2 = 0 ∧ j%2 = 0 ∧ (i/2+j/2)%2 = 0) by omega]
  ring

private theorem anti_comm (i j : ℕ) : anti i j = anti j i := by
  simp only [anti, Nat.add_comm (i/2), and_left_comm]

private theorem trace_coeff (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) (i j : ℕ) :
    coeff i (coeff j (2 * invSeries ζ - diagonalCount k)) = anti i j := by
  have he := Dic.invariant_trace k hk ζ hζ i j
  rw [diag_card, diag_card] at he
  have h := congrArg (Nat.cast : ℕ → ℚ) he
  rw [two_mul, map_sub, map_add, map_sub, map_add, invSeries, diagonalCount, H, encode, encode,
    coeff_mk,coeff_mk,coeff_mk,coeff_mk,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (Dic.balanced k)
      (fun w => Dic.quadDeg w = (i,j))),
    Nat.card_congr (Equiv.subtypeEquivRight (fun w =>
      and_comm (a := Dic.balanced k w) (b := Dic.quadDeg w = (i,j))))]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, apply_ite Nat.cast, Nat.cast_one,
    Nat.cast_zero] at h
  unfold anti
  linear_combination h


/-- The trace of the non-diagonal coset, with both denominators cleared. -/
theorem anti_trace (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    (2 * invSeries ζ - diagonalCount k) * ((1+x^2)*(1+y^2)) = 1 := by
  let A := 2 * invSeries ζ - diagonalCount k
  have hx (i j : ℕ) :
      coeff i (coeff j ((1+x^2)*A)) = if i = 0 then anti 0 j else 0 := by
    rw [add_mul, one_mul, x, ← map_pow, map_add, coeff_C_mul, map_add, coeff_X_pow_mul']
    unfold A
    rw [trace_coeff k hk ζ hζ]
    match i with
    | 0 => simp
    | 1 => simp [anti]
    | n+2 =>
      rw [ite_eq_left (by omega), Nat.add_sub_cancel, trace_coeff k hk ζ hζ, anti_step, ite_eq_right (by omega)]
  change A * _ = _
  rw [mul_comm, mul_comm (1+x^2), mul_assoc, add_mul (1:R), one_mul]
  ext j i
  rw [map_add, map_add, hx, y, coeff_X_pow_mul']
  match j with
  | 0 => simp [anti, coeff_one]
  | 1 => simp [anti, coeff_one]
  | n+2 =>
    rw [ite_eq_left (show 2 ≤ n+2 by omega), Nat.add_sub_cancel, hx, coeff_one, ite_eq_right (show n+2 ≠ 0 by omega), map_zero,
      anti_comm 0 (n+2), anti_comm 0 n]
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left hi, anti_step]
    · rw [ite_eq_right hi, ite_eq_right hi, add_zero]

end Nakai.Count
end
