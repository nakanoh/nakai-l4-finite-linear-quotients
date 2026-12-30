module
public import Coefficients
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp

/-! A uniform denominator certificate for the full series, valid from degree zero. -/
@[expose] public section
noncomputable section
namespace Nakai.Series
variable {R : Type*} [CommRing R]

def block (x : R) (L d : ℕ) := ∑ i ∈ Finset.range (L/d), (x^d)^i

theorem block_mul (x : R) {L d : ℕ} (h : d ∣ L) : block x L d * (1-x^d) = 1-x^L := by
  rw [block, geom_sum_mul_neg, ← pow_mul, Nat.mul_div_cancel' h]

def numerator (x : R) (k L : ℕ) :=
  baseNum x * block x L 1 ^ 3 * block x L 4 -
  x^(2*k+1) * block x L 1 ^ 2 * block x L 2 * block x L (2*k)

theorem uniform_den {k L : ℕ} (hk : 2 ≤ k) (h4 : 4 ∣ L) (hd : 2*k ∣ L) :
    series k * (1-PowerSeries.X^L)^4 = numerator PowerSeries.X k L := by
  let t : PowerSeries ℚ := PowerSeries.X
  have b1 : block t L 1 * (1-t) = 1-t^L := by simpa using block_mul t (one_dvd L)
  have b4 := block_mul t h4
  have b2 := block_mul t (dvd_trans (by decide : 2 ∣ 4) h4)
  have bd := block_mul t hd
  change series k * (1-t^L)^4 = numerator t k L
  rw [series, sub_mul, numerator]
  congr 1
  · have he : (1-t^L)^4 = baseDen t * block t L 1 ^ 3 * block t L 4 := by
      calc
        _ = (block t L 1 * (1-t))^3 * (block t L 4 * (1-t^4)) := by rw [b1,b4]; ring
        _ = _ := by unfold baseDen; ring
    rw [he, ← mul_assoc, ← mul_assoc, base_eq]
  · have he : (1-t^L)^4 = corrDen t (t^(2*k)) * block t L 1^2 * block t L 2 *
        block t L (2*k) := by
      calc
        _ = (block t L 1*(1-t))^2 * (block t L 2*(1-t^2)) *
            (block t L (2*k)*(1-t^(2*k))) := by rw [b1,b2,bd]; ring
        _ = _ := by unfold corrDen; ring
    rw [he, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (kernelSeries k),
      kernel_eq (by omega), mul_one]

open Polynomial

theorem block_degree {L d : ℕ} (h : d ∣ L) :
    (block (X : ℚ[X]) L d).natDegree ≤ L-d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [← pow_mul, natDegree_X_pow]
  have hm := Nat.mul_le_mul_left d (Finset.mem_range.mp hi)
  rw [Nat.mul_div_cancel' h, Nat.mul_succ] at hm
  omega

theorem numerator_degree {k L : ℕ} (hL : 0 < L) (h4 : 4 ∣ L) (hd : 2*k ∣ L) :
    (numerator (X : ℚ[X]) k L).natDegree < 4*L := by
  have hb : (baseNum (X : ℚ[X])).natDegree ≤ 5 := by
    unfold baseNum
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have a := natDegree_add_le ((X : ℚ[X])^3 + 2*X^2 + 2*X) 3
    have b := natDegree_add_le ((X : ℚ[X])^3 + 2*X^2) (2*X)
    have c := natDegree_add_le ((X : ℚ[X])^3) (2*X^2)
    have d := natDegree_mul_le (p := (2 : ℚ[X])) (q := X^2)
    have e := natDegree_mul_le (p := (2 : ℚ[X])) (q := X)
    simp only [natDegree_X_pow, natDegree_ofNat, natDegree_X] at a b c d e
    omega
  have hb1 := block_degree (one_dvd L)
  have hb4 := block_degree h4
  have hb2 := block_degree (dvd_trans (by decide : 2 ∣ 4) h4)
  have hbd := block_degree hd
  have h := Nat.le_of_dvd hL h4
  have h' := Nat.le_of_dvd hL hd
  unfold numerator
  refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add hb natDegree_pow_le)) hb4)) ?_
    omega
  · refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add le_rfl natDegree_pow_le)) hb2)) hbd)) ?_
    rw [natDegree_X_pow]
    omega

def shortNum (x : R) (k L : ℕ) :=
  baseNum x * block x L 1 ^ 2 * block x L 4 -
  x^(2*k+1) * block x L 1 * block x L 2 * block x L (2*k)

theorem short_den {k L : ℕ} (hk : 2 ≤ k) (hL : 0 < L) (h4 : 4 ∣ L) (hd : 2*k ∣ L) :
    series k * (1-PowerSeries.X^L)^3 * (1-PowerSeries.X) =
      shortNum PowerSeries.X k L := by
  let t : PowerSeries ℚ := PowerSeries.X
  have hb : (1-t)*block t L 1 = 1-t^L := by
    rw [mul_comm]; simpa using block_mul t (one_dvd L)
  have hne : block t L 1 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hb
    simpa [t, hL.ne'] using congrArg PowerSeries.constantCoeff hb
  apply mul_right_cancel₀ hne
  rw [mul_assoc, hb, mul_assoc, ← pow_succ, uniform_den hk h4 hd]
  unfold numerator shortNum
  ring

theorem map_short {S : Type*} [CommRing S] (f : R →+* S) (x : R) (k L : ℕ) :
    f (shortNum x k L) = shortNum (f x) k L := by
  simp only [shortNum, baseNum, block, map_mul, map_pow, map_sub, map_add, map_ofNat, map_sum]

theorem short_degree {k L : ℕ} (hL : 0 < L) (h4 : 4 ∣ L) (hd : 2*k ∣ L) :
    (shortNum (X : ℚ[X]) k L).natDegree < 3*L := by
  have hb : (baseNum (X : ℚ[X])).natDegree ≤ 5 := by
    unfold baseNum
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have a := natDegree_add_le ((X : ℚ[X])^3 + 2*X^2 + 2*X) 3
    have b := natDegree_add_le ((X : ℚ[X])^3 + 2*X^2) (2*X)
    have c := natDegree_add_le ((X : ℚ[X])^3) (2*X^2)
    have d := natDegree_mul_le (p := (2 : ℚ[X])) (q := X^2)
    have e := natDegree_mul_le (p := (2 : ℚ[X])) (q := X)
    simp only [natDegree_X_pow, natDegree_ofNat, natDegree_X] at a b c d e
    omega
  have hb1 := block_degree (one_dvd L)
  have hb4 := block_degree h4
  have hb2 := block_degree (dvd_trans (by decide : 2 ∣ 4) h4)
  have hbd := block_degree hd
  have h := Nat.le_of_dvd hL h4
  have h' := Nat.le_of_dvd hL hd
  unfold shortNum
  refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add hb natDegree_pow_le)) hb4)) ?_
    omega
  · refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add le_rfl hb1)) hb2)) hbd)) ?_
    rw [natDegree_X_pow]
    omega

theorem sum_eval (F : PowerSeries ℚ) (P : ℚ[X]) (h : F * (1-PowerSeries.X : PowerSeries ℚ) = (P : PowerSeries ℚ))
    (n : ℕ) (hn : P.natDegree ≤ n) : PowerSeries.coeff n F = P.eval 1 := by
  have hs := residue_formula (d := 1) one_pos 0 F P (by simpa using h) n
  rw [hs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, eval_eq_sum_range' (by omega :
    P.natDegree < n.succ)]
  simp [coeff_coe]


def leading (k : ℕ) : ℚ := (8*k-1 : ℚ)/(24*k)

theorem eval_short {k L : ℕ} (hk : 2 ≤ k) (h4 : 4 ∣ L) (hd : 2*k ∣ L) :
    (shortNum (X : ℚ[X]) k L).eval 1 = 6 * leading k * (L:ℚ)^3 := by
  have val (d : ℕ) (hd' : 0 < d) (hdiv : d ∣ L) :
      block (1 : ℚ) L d = (L : ℚ)/d := by
    simp only [block, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hd'.ne')).mpr
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
  change evalRingHom (1 : ℚ) (shortNum X k L) = _
  rw [map_short, show evalRingHom (1 : ℚ) X = 1 from eval_X,
    shortNum, val 1 one_pos (one_dvd _), val 4 (by decide) h4,
    val 2 (by decide) (dvd_trans (by decide : 2 ∣ 4) h4), val (2*k) (by omega) hd]
  have hp : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [baseNum, leading, one_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring


theorem third_difference {k L : ℕ} (hk : 2 ≤ k) (hL : 0 < L)
    (h4 : 4 ∣ L) (hd : 2*k ∣ L) (j : ℕ) :
    lengthCoeff k (j+3*L) - 3*lengthCoeff k (j+2*L) +
      3*lengthCoeff k (j+L) - lengthCoeff k j = 6 * leading k * (L:ℚ)^3 := by
  have hp : series k * (1-PowerSeries.X^L)^3 * (1-PowerSeries.X) =
      coeToPowerSeries.ringHom (shortNum X k L) := by
    rw [short_den hk hL h4 hd, map_short,
      coeToPowerSeries.ringHom_apply, coe_X]
  have hs := sum_eval _ _ hp (j+3*L) ((short_degree hL h4 hd).le.trans (by omega))
  rw [eval_short hk h4 hd] at hs
  let t := (PowerSeries.X : PowerSeries ℚ)
  have ex : series k * (1-t^L)^3 = series k - 3*(series k*t^L) + 3*(series k*t^(2*L))
      - series k*t^(3*L) := by rw [Nat.mul_comm 2, Nat.mul_comm 3, pow_mul, pow_mul]; ring
  rw [ex, map_sub, map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
    ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    show j+3*L-L = j+2*L by omega, show j+3*L-2*L = j+L by omega,
    Nat.add_sub_cancel] at hs
  exact hs


private theorem cubic_of_third (f : ℕ → ℚ) (a : ℚ)
    (h : ∀ n, f (n+3) - 3*f (n+2) + 3*f (n+1) - f n = 6*a) :
    ∃ b c d : ℚ, ∀ n : ℕ, f n = a*n^3 + b*n^2 + c*n + d := by
  let b := (f 2 - 2*f 1 + f 0 - 6*a)/2
  let c := f 1 - f 0 - a - b
  refine ⟨b,c,f 0,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [c]
    | 2 => norm_num [c,b]; ring
    | m+3 =>
      have hm := h m
      rw [ih (m+2) (by omega), ih (m+1) (by omega), ih m (by omega)] at hm
      push_cast at hm ⊢
      linarith only [hm]

/-- Every progression with step lcm(4,2k) is cubic, with the same leading
coefficient in the original degree variable j = r + nL. -/
theorem cubic {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    let L := Nat.lcm 4 (2*k)
    ∃ b c d : ℚ, ∀ n : ℕ, lengthCoeff k (r+n*L) =
      leading k * (L:ℚ)^3 * n^3 + b*n^2 + c*n + d := by
  let L := Nat.lcm 4 (2*k)
  apply cubic_of_third (fun n => lengthCoeff k (r+n*L)) (leading k * (L:ℚ)^3)
  intro n
  have h := third_difference hk (Nat.lcm_pos (by decide : 0 < 4) (by omega : 0 < 2*k))
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) (r+n*L)
  simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  simpa only [mul_assoc] using h

end Nakai.Series
