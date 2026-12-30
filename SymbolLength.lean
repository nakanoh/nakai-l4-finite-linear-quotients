module
public import TraceCount
public import StandardCount
public import TotalSlice
public import AntiTrace
public import Mathlib.Tactic.LinearCombination

/-! Difference of the two Hilbert series. Its coefficients in dual order
are proved to be polynomials in the point degree before evaluation at one. -/
@[expose] public section
noncomputable section
namespace Nakai.Count
open PowerSeries Series

set_option maxHeartbeats 4000000 in
private theorem combine {A : Type*} [CommRing A] (u v a b U P : A)
    (hu : U * traceDen u v a b = traceNum u v a b)
    (hp : P * ((1-a)*(1-u^4)*(u-a*v)*(1-u^3*v)*(1-u*v)) =
      u * normalNum u v a) :
    (U-P) * (cancelled u v a * reducedDen u v a b) = gapNum u v a b := by
  unfold traceDen at hu
  unfold cancelled reducedDen gapNum
  linear_combination (u-a*v)*(1-u^3*v) * hu - 2*(u-v)^2*(1-v^4)*(1-b) * hp

theorem counted_gap (k : ℕ) (hk : 2 ≤ k) (U : R)
    (hu : (2*U-diagonalCount k)*((1+x^2)*(1+y^2)) = 1) :
    (U-H (Dic.standardDeg k)) *
      (cancelled x y (x^(2*k))*reducedDen x y (x^(2*k)) (y^(2*k))) =
      gapNum x y (x^(2*k)) (y^(2*k)) := by
  apply combine _ _ _ _ _ _ (trace_series k (by omega) _ hu)
  have h : x - x^(2*k) * y = x * (1 - x^(2*k-1) * y) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [h, ← standardCount k hk]
  ring

def expand : BiSeries →+* R := PowerSeries.map Polynomial.coeToPowerSeries.ringHom

theorem expand_injective : Function.Injective expand :=
  PowerSeries.map_injective _ (Polynomial.coe_injective ℚ)

@[simp] theorem expand_s : expand s = x := by
  simp [expand, s, x]
@[simp] theorem expand_t : expand t = y := by
  simp [expand, t, y]

theorem counted_eq (k : ℕ) (hk : 2 ≤ k) (U : R)
    (hu : (2*U-diagonalCount k)*((1+x^2)*(1+y^2)) = 1) :
    expand (polynomialGap k) = U - H (Dic.standardDeg k) := by
  let d := cancelled s t (s^(2*k)) * reducedDen s t (s^(2*k)) (t^(2*k))
  have hd : d ≠ 0 := by
    apply mul_ne_zero (cancel_nonzero hk)
    intro h
    have he := congrArg constantCoeff h
    simp [reducedDen, s, t, show 2*k ≠ 0 by omega, Polynomial.X_ne_zero] at he
  have hd' : expand d ≠ 0 := fun h => hd (expand_injective (h.trans (map_zero expand).symm))
  apply mul_right_cancel₀ hd'
  rw [← map_mul, show polynomialGap k * d = _ from polynomial_identity hk]
  symm
  simpa only [d, gapNum, cancelled, reducedDen, traceNum, normalNum, map_add, map_mul, map_sub,
    map_one, map_pow, map_ofNat, expand_s, expand_t] using counted_gap k hk U hu

open Module

theorem symbol_bidegrees (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) (i j : ℕ) :
    (coeff j (polynomialGap k)).coeff i =
    (finrank ℂ (Dic.invariantPart ζ i j) : ℚ) -
    (finrank ℂ ↥((Dic.symbolAlgebra ζ).toSubmodule ⊓ Dic.homogeneous i j) : ℚ) := by
  have he := counted_eq k hk _ (anti_trace k (by omega) ζ hζ)
  have h := congrArg (fun r : R => coeff i (coeff j r)) he
  rw [Dic.standard_slice k (by omega) ζ hζ]
  simpa only [expand, coeff_map, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    map_sub, invSeries, encode, H, coeff_mk] using h

theorem symbol_length (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) (j : ℕ) :
    FiniteDimensional ℂ (Dic.SymbolQuotient ζ j) ∧
      (finrank ℂ (Dic.SymbolQuotient ζ j) : ℚ) = lengthCoeff k j := by
  rw [← polynomial_gap_lengths hk]
  exact Dic.total_slice k (by omega) ζ hζ j _ fun i => symbol_bidegrees k hk ζ hζ i j

/-- A polynomial in the coefficient degree is forced by the actual ranks. -/
theorem block_polynomial (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (j : ℕ) : ∃! p : Polynomial ℚ, ∀ i, p.coeff i = (finrank ℂ (Dic.block ζ j i) : ℚ) := by
  have hp (i : ℕ) : (coeff j (polynomialGap k)).coeff i = (finrank ℂ (Dic.block ζ j i) : ℚ) := by
    rw [symbol_bidegrees k hk ζ hζ, sub_eq_iff_eq_add]
    simpa only [Dic.prodSpace, Nat.cast_add] using
      congrArg (fun n : ℕ => (n : ℚ)) (Dic.rankBlock ζ j i).symm
  exact ⟨_, hp, fun p h => by ext i; exact (h i).trans (hp i).symm⟩

/-- The unique polynomial in each degree with coefficients given by the
dimensions of the images of invariant symbols modulo the product algebra. -/
def symbolHilbert (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) : BiSeries :=
  mk fun j => (block_polynomial k hk ζ hζ j).exists.choose

theorem symbolHilbert_coeff (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) (i j : ℕ) :
    (coeff j (symbolHilbert k hk ζ hζ)).coeff i = (finrank ℂ (Dic.block ζ j i) : ℚ) := by
  rw [symbolHilbert, coeff_mk]
  exact (block_polynomial k hk ζ hζ j).exists.choose_spec i

/-- The previously assumed cleared identity for the actual symbol quotient. -/
theorem symbol_identity (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    HilbertIdentity k (symbolHilbert k hk ζ hζ) := by
  apply (unique_hilbert hk _).mpr
  apply PowerSeries.ext
  intro j
  ext i
  rw [symbolHilbert_coeff, symbol_bidegrees k hk ζ hζ, eq_sub_iff_add_eq]
  simpa only [Dic.prodSpace, Nat.cast_add] using
    congrArg (fun n : ℕ => (n : ℚ)) (Dic.rankBlock ζ j i)

/-- Equality (7) for the complete sequence of actual symbol dimensions. -/
theorem symbol_rational (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    (mk fun j => (finrank ℂ (Dic.SymbolQuotient ζ j) : ℚ)) =
      base - X^(2*k+1) * kernelSeries k := by
  apply PowerSeries.ext
  intro j
  rw [coeff_mk]
  exact (symbol_length k hk ζ hζ j).2

theorem symbol_first_difference (k l : ℕ) (hk : 2 ≤ k) (hkl : k < l)
    (ζ η : ℂˣ) (hζ : orderOf ζ = 2*k) (hη : orderOf η = 2*l) :
    (∀ j ≤ 2*k, finrank ℂ (Dic.SymbolQuotient ζ j) = finrank ℂ (Dic.SymbolQuotient η j)) ∧
    finrank ℂ (Dic.SymbolQuotient η (2*k+1)) = finrank ℂ (Dic.SymbolQuotient ζ (2*k+1)) + 1 := by
  obtain ⟨h,g⟩ := first_difference hk hkl
  constructor
  · intro j hj
    apply Nat.cast_injective (R := ℚ)
    rw [(symbol_length k hk ζ hζ j).2, (symbol_length l (by omega) η hη j).2, h j hj]
  · apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_add, Nat.cast_one, (symbol_length k hk ζ hζ _).2,
      (symbol_length l (by omega) η hη _).2, add_comm (lengthCoeff k _) (1:ℚ)]
    exact sub_eq_iff_eq_add.mp g

theorem symbol_onset (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) (j : ℕ) :
    Nontrivial (Dic.SymbolQuotient ζ j) ↔ 2 ≤ j := by
  have := (symbol_length k hk ζ hζ j).1
  rw [← show 0 < finrank ℂ (Dic.SymbolQuotient ζ j) ↔ Nontrivial (Dic.SymbolQuotient ζ j) from Module.finrank_pos_iff]
  obtain ⟨h0,h1,_,hp⟩ := onset hk
  have he := (symbol_length k hk ζ hζ j).2
  constructor
  · intro h
    by_contra hn
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [h0, Nat.cast_eq_zero] at he
      omega
    · rw [h1, Nat.cast_eq_zero] at he
      omega
  · intro h
    have hp' := hp j h
    rw [← he] at hp'
    exact_mod_cast hp'

def SymbolStep (ζ : ℂˣ) (L : ℕ) : Prop :=
  ∀ r : ℕ, ∃ a b c d : ℚ, ∀ n : ℕ, (finrank ℂ (Dic.SymbolQuotient ζ (r+n*L)) : ℚ) =
    a*n^3 + b*n^2 + c*n + d

theorem symbol_period (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    IsLeast {L : ℕ | 0 < L ∧ SymbolStep ζ L} (Nat.lcm 4 (2*k)) := by
  have he : SymbolStep ζ = CubicStep k := by
    funext L
    simp only [SymbolStep, CubicStep, fun j => (symbol_length k hk ζ hζ j).2]
  rw [he]
  exact least_cubic_step hk

theorem symbol_cubic (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) (r : ℕ) :
    let L := Nat.lcm 4 (2*k)
    ∃ b c d : ℚ, ∀ n : ℕ, (finrank ℂ (Dic.SymbolQuotient ζ (r+n*L)) : ℚ) =
      ((8*k-1:ℚ)/(24*k)) * (L:ℚ)^3 * n^3 + b*n^2 + c*n + d := by
  simp only [fun j => (symbol_length k hk ζ hζ j).2]
  exact cubic hk r

end Nakai.Count
