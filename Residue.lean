module

public import Bigraded
public import Mathlib.Data.Nat.ModEq

/-! Counting two exponents with a common residue modulo d. -/

@[expose] public section
noncomputable section
namespace Nakai.Count

/-- Series L of §8.3 for arbitrary positive monomial bidegrees. -/
def L (d : ℕ) (v w : Deg) : R :=
  H (fun p : {a : ℕ × ℕ // a.1 ≡ a.2 [MOD d]} => times (axis v) (axis w) p.val)

private theorem pow_weight (v : Deg) (n : ℕ) : weight (axis v n) = weight v ^ n := by
  simp only [weight, axis, mul_pow, pow_mul]

private theorem weight_sum (v w : Deg) : weight (v+w) = weight v * weight w := by
  simp only [weight, Prod.fst_add, Prod.snd_add, pow_add]
  ring

private def residues (d : ℕ) (v : Deg) (i : Fin d) := axis v i.val

private theorem finite_residues (d : ℕ) (v : Deg) (hv : 0 < v.1 + v.2) :
    H (residues d v) * (1 - weight v) = 1 - weight v ^ d := by
  let f : Fin d ⊕ ℕ → ℕ := Sum.elim Fin.val (fun n => d+n)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) he <;> simp [f] at he ⊢ <;> omega
    · intro n
      by_cases h : n < d
      · exact ⟨.inl ⟨n,h⟩, rfl⟩
      · exact ⟨.inr (n-d), Nat.add_sub_of_le (Nat.le_of_not_lt h)⟩
  have hs : H (Sum.elim (residues d v) (fun i => axis v d + axis v i)) = H (axis v) := by
    apply H_congr f hf
    rintro (a|n)
    · rfl
    · simp [f, axis, Nat.mul_add]
  rw [H_sum _ _ (by intro; infer_instance) (lf_shift (lf_axis v hv) _), H_shift,
    pow_weight] at hs
  have he := congrArg (fun z => z * (1-weight v)) hs
  change (_ + _) * _ = _ * _ at he
  rw [add_mul, mul_assoc, H_axis v hv, mul_one] at he
  exact eq_sub_of_add_eq he

private def residueEquiv {d : ℕ} (hd : 0 < d) :
    (Fin d × ℕ × ℕ) ≃ {a : ℕ × ℕ // a.1 ≡ a.2 [MOD d]} where
  toFun p := ⟨(p.1.val + d*p.2.1,p.1.val + d*p.2.2), by simp [Nat.ModEq]⟩
  invFun p := (⟨p.val.1 % d, Nat.mod_lt _ hd⟩, p.val.1/d, p.val.2/d)
  left_inv := by
    rintro ⟨a,b,c⟩
    simp [Nat.mod_eq_of_lt a.isLt, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt a.isLt]
  right_inv := by
    rintro ⟨⟨a,b⟩,h⟩
    change a % d = b % d at h
    apply Subtype.ext
    exact Prod.ext (Nat.mod_add_div _ _) (by
      change a%d + d*(b/d) = b
      rw [h, Nat.mod_add_div])

private theorem decomposition {d : ℕ} (hd : 0 < d) (v w : Deg)
    (hv : 0 < v.1+v.2) (hw : 0 < w.1+w.2) :
    L d v w = H (residues d (v+w)) * (H (axis (axis v d)) * H (axis (axis w d))) := by
  have lv := lf_axis (axis v d) (by simp only [axis, ← Nat.add_mul]; exact Nat.mul_pos hv hd)
  have lw := lf_axis (axis w d) (by simp only [axis, ← Nat.add_mul]; exact Nat.mul_pos hw hd)
  rw [← H_times lv lw, ← H_times (d := residues d (v+w)) (by intro; infer_instance)
    (lf_times lv lw)]
  symm
  apply H_congr (residueEquiv hd) (residueEquiv hd).bijective
  rintro ⟨a,b,c⟩
  apply Prod.ext <;> simp [residueEquiv, times, residues, axis] <;> ring

theorem L_identity {d : ℕ} (hd : 0 < d) (v w : Deg)
    (hv : 0 < v.1 + v.2) (hw : 0 < w.1 + w.2) :
    L d v w * ((1-weight v*weight w)*(1-weight v ^ d)*(1-weight w ^ d)) =
      1 - (weight v * weight w)^d := by
  have hdv := H_axis (axis v d) (by simp only [axis, ← Nat.add_mul]; exact Nat.mul_pos hv hd)
  have hdw := H_axis (axis w d) (by simp only [axis, ← Nat.add_mul]; exact Nat.mul_pos hw hd)
  have h := finite_residues d (v+w) (by simp only [Prod.fst_add, Prod.snd_add]; omega)
  rw [weight_sum] at h
  rw [pow_weight] at hdv hdw
  rw [decomposition hd v w hv hw, ← h]
  calc
    _ = H (residues d (v+w)) * (1-weight v*weight w) *
      (H (axis (axis v d)) * (1-weight v ^ d)) *
      (H (axis (axis w d)) * (1-weight w ^ d)) := by ring
    _ = _ := by rw [hdv, hdw, mul_one, mul_one]

end Nakai.Count
