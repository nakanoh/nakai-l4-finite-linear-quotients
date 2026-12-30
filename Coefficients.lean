module
public import Lengths
public import Mathlib.Data.Nat.Choose.Basic

/-! Uniform period denominators and the binary dihedral coefficients. -/
@[expose] public section
noncomputable section
namespace Nakai.Series
open PowerSeries

def accumulate (d : ℕ) (f : ℚ⟦X⟧) := f * (1-X^d)⁻¹

theorem accum_eq {d : ℕ} (hd : 0 < d) (f : ℚ⟦X⟧) :
    accumulate d f * (1-X^d) = f := by
  rw [accumulate, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  simp [hd.ne']

theorem accum_step {d : ℕ} (hd : 0 < d) (f : ℚ⟦X⟧) (j : ℕ) :
    coeff j (accumulate d f) =
      coeff j f + if d ≤ j then coeff (j-d) (accumulate d f) else 0 := by
  have h := congrArg (coeff j) (accum_eq hd f)
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow'] at h
  exact sub_eq_iff_eq_add.mp h

theorem accum_nonneg {d : ℕ} (hd : 0 < d) {f : ℚ⟦X⟧} (hf : ∀ j, 0 ≤ coeff j f) (j : ℕ) :
    0 ≤ coeff j (accumulate d f) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [accum_step hd]
    exact add_nonneg (hf j) (by split; exact ih _ (by omega); exact le_rfl)

def binomialSeries (d c : ℕ) : ℚ⟦X⟧ :=
  mk fun j => if d ∣ j then (Nat.choose (c+j/d) c : ℚ) else 0

theorem binomial_coeff (d c j : ℕ) :
    coeff j (binomialSeries d c) = if d ∣ j then (Nat.choose (c+j/d) c : ℚ) else 0 :=
  coeff_mk _ _

theorem binomial_step {d : ℕ} (hd : 0 < d) (c : ℕ) :
    binomialSeries d (c+1) * (1-X^d) = binomialSeries d c := by
  ext j
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', binomial_coeff, binomial_coeff d c j]
  by_cases h : d ≤ j
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [ite_eq_left h, Nat.add_sub_cancel_left, binomial_coeff, Nat.add_div_left _ hd,
      Nat.dvd_add_right (Nat.dvd_refl d)]
    split
    · rw [← Nat.add_assoc, Nat.choose, Nat.cast_add, add_sub_cancel_right, Nat.add_right_comm c 1, Nat.add_assoc]
    · simp
  · rw [ite_eq_right h, sub_zero, Nat.div_eq_of_lt (by omega)]
    simp

theorem binomial_inv {d : ℕ} (hd : 0 < d) (c : ℕ) :
    binomialSeries d c * (1-X^d)^(c+1) = 1 := by
  induction c with
  | zero =>
    rw [pow_one]
    ext j
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', binomial_coeff, coeff_one]
    by_cases h : d ≤ j
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [ite_eq_left h, Nat.add_sub_cancel_left, binomial_coeff, Nat.dvd_add_right (Nat.dvd_refl d)]
      simp [hd.ne']
    · rw [ite_eq_right h, sub_zero]
      by_cases hj : j = 0
      · simp [hj]
      · have hn : ¬d ∣ j := fun he => h (Nat.le_of_dvd (by omega) he)
        simp [hn, hj]
  | succ c ih => rw [pow_succ', ← mul_assoc, binomial_step hd, ih]

/-- The coefficient formula of §5.1 with pole order c+1. -/
theorem residue_formula {d : ℕ} (hd : 0 < d) (c : ℕ) (F P : ℚ⟦X⟧)
    (h : F * (1-X^d)^(c+1) = P) (n : ℕ) :
    coeff n F = ∑ p ∈ Finset.antidiagonal n, coeff p.1 P *
      (if d ∣ p.2 then (Nat.choose (c+p.2/d) c : ℚ) else 0) := by
  have hu : F = P * binomialSeries d c := by
    rw [← h, mul_assoc, mul_comm _ (binomialSeries d c), binomial_inv hd, mul_one]
  rw [hu, coeff_mul]
  simp only [binomial_coeff]


theorem geom_eq {d : ℕ} (hd : 0 < d) :
    ((1-X^d : ℚ⟦X⟧)⁻¹) = binomialSeries d 0 := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp [hd.ne'])).mpr
  simpa using binomial_inv hd 0

def seed (k : ℕ) : ℚ⟦X⟧ :=
  (X^5 + 2*X^4 + 2*X^3 + 3*X^2) * binomialSeries 1 0 -
  (X^(2*k+1) + X^(2*k+3)) * binomialSeries (2*k) 0

theorem seed_eq {k : ℕ} (hk : 2 ≤ k) :
    series k * ((1-X)^2*(1-X^4)) = seed k := by
  have h : 0 < 2*k := by omega
  have hb : base * ((1-X)^2*(1-X^4)) =
      (X^5 + 2*X^4 + 2*X^3 + 3*X^2) * binomialSeries 1 0 := by
    apply mul_right_cancel₀ (show (1-X : ℚ⟦X⟧) ≠ 0 from by
      intro hz; simpa using congrArg constantCoeff hz)
    rw [mul_assoc, show ((1-X)^2*(1-X^4))*(1-X : ℚ⟦X⟧) = baseDen X from by
      unfold baseDen; ring, base_eq, mul_assoc,
      show binomialSeries 1 0 * (1-X) = 1 from by simpa using binomial_inv (d := 1) one_pos 0]
    unfold baseNum
    ring
  rw [series, sub_mul, hb, seed]
  congr 1
  apply mul_right_cancel₀ (show (1-X^(2*k) : ℚ⟦X⟧) ≠ 0 from by
    intro hz; simpa [h.ne'] using congrArg constantCoeff hz)
  rw [mul_assoc, mul_assoc,
    show (1-X)^2*(1-X^4)*(1-X^(2*k) : ℚ⟦X⟧) =
      corrDen X (X^(2*k)) * (1+X^2) from by unfold corrDen; ring,
    ← mul_assoc (kernelSeries k), kernel_eq (by omega), one_mul, mul_assoc,
    show binomialSeries (2*k) 0 * (1-X^(2*k)) = 1 from by simpa using binomial_inv h 0]
  ring


theorem shifted {a d j : ℕ} :
    coeff j (X^a * binomialSeries d 0) =
    if a ≤ j then (if d ∣ j-a then 1 else 0) else 0 := by
  simp [coeff_X_pow_mul', binomial_coeff]

theorem seed_coeff (k j : ℕ) :
    coeff j (seed k) =
      (if 5 ≤ j then 1 else 0) + 2 * (if 4 ≤ j then 1 else 0) +
      2 * (if 3 ≤ j then 1 else 0) + 3 * (if 2 ≤ j then 1 else 0) -
      ((if 2*k+1 ≤ j then (if 2*k ∣ j-(2*k+1) then 1 else 0) else 0) +
       (if 2*k+3 ≤ j then (if 2*k ∣ j-(2*k+3) then 1 else 0) else 0)) := by
  simp only [seed, add_mul, mul_assoc, map_sub, map_add, coeff_ofNat_mul, shifted, one_dvd,
    ite_true]

theorem seed_nonneg {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : 0 ≤ coeff j (seed k) := by
  rw [seed_coeff]
  by_cases hj : 2 ≤ j
  · rw [ite_eq_left hj]
    have bound (a : ℕ) : (if a ≤ j then (if 2*k ∣ j-a then (1:ℚ) else 0) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have low (a : ℕ) : 0 ≤ (if a ≤ j then (1:ℚ) else 0) := by split <;> norm_num
    linarith only [low 5, low 4, low 3, bound (2*k+1), bound (2*k+3)]
  · simp [hj, show ¬ 5 ≤ j by omega, show ¬ 4 ≤ j by omega, show ¬ 3 ≤ j by omega,
      show ¬ 2*k+1 ≤ j by omega, show ¬ 2*k+3 ≤ j by omega]

theorem cumulative {k : ℕ} (hk : 2 ≤ k) :
    series k = accumulate 1 (accumulate 1 (accumulate 4 (seed k))) := by
  have step (f : ℚ⟦X⟧) : accumulate 1 f * (1-X) = f := by simpa using accum_eq one_pos f
  apply mul_right_cancel₀ (show ((1-X)^2*(1-X^4) : ℚ⟦X⟧) ≠ 0 from by
    intro hz; simpa using congrArg constantCoeff hz)
  rw [seed_eq hk, ← mul_assoc, pow_two, ← mul_assoc, step, step, accum_eq (by decide)]

theorem onset {k : ℕ} (hk : 2 ≤ k) :
    lengthCoeff k 0 = 0 ∧ lengthCoeff k 1 = 0 ∧ lengthCoeff k 2 = 3 ∧
      ∀ j ≥ 2, 0 < lengthCoeff k j := by
  have step (j : ℕ) :
      lengthCoeff k j = coeff j (accumulate 1 (accumulate 4 (seed k))) +
        if 1 ≤ j then lengthCoeff k (j-1) else 0 := by
    unfold lengthCoeff
    rw [cumulative hk]
    exact accum_step one_pos _ _
  have h0 : lengthCoeff k 0 = 0 := by
    rw [step, accum_step one_pos, accum_step (by decide), seed_coeff]
    simp
  have h1 : lengthCoeff k 1 = 0 := by
    rw [step, accum_step one_pos, accum_step (by decide), seed_coeff]
    have hz : coeff 0 (accumulate 1 (accumulate 4 (seed k))) = 0 := by
      simpa using (step 0).symm.trans h0
    simp [hz, h0, show ¬ 2*k+1 ≤ 1 by omega]
  have h2 : lengthCoeff k 2 = 3 := by
    rw [step, accum_step one_pos, accum_step (by decide), seed_coeff]
    have hz : coeff 1 (accumulate 1 (accumulate 4 (seed k))) = 0 := by
      simpa [h0] using (step 1).symm.trans h1
    norm_num [hz, h1, show ¬ 2*k+1 ≤ 2 by omega]
  refine ⟨h0, h1, h2, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rw [h2]; norm_num
  | succ j _ ih =>
    rw [step (j+1), ite_eq_left (by omega), Nat.add_sub_cancel]
    exact add_pos_of_nonneg_of_pos (accum_nonneg one_pos
      (accum_nonneg (by decide) (seed_nonneg hk)) _) ih

end Nakai.Series
