module
public import PolynomialGap

/-! Exact counting of locally finite bigraded sets in iterated power series. -/
@[expose] public section
noncomputable section
namespace Nakai.Count
open PowerSeries

abbrev R := PowerSeries (PowerSeries ℚ)
abbrev Deg := ℕ × ℕ
def x : R := C X
def y : R := X
def weight (d : Deg) : R := x^d.1*y^d.2
def encode (a : ℕ → ℕ → ℕ) : R := mk fun j => mk fun i => (a i j : ℚ)
variable {α β : Type}
def LocFin (d : α → Deg) : Prop := ∀ c, Finite {a // d a = c}
def H (d : α → Deg) : R := encode fun i j => Nat.card {a // d a = (i,j)}

def times (d : α → Deg) (e : β → Deg) (p : α × β) : Deg := d p.1 + e p.2
def axis (v : Deg) (n : ℕ) : Deg := (v.1*n,v.2*n)

theorem H_congr {d : α → Deg} {e : β → Deg} (f : α → β)
    (hf : Function.Bijective f) (hd : ∀ a, e (f a) = d a) : H d = H e := by
  ext j i
  simp only [H, encode, coeff_mk]
  congr 1
  exact Nat.card_congr ((Equiv.ofBijective f hf).subtypeEquiv (by
    intro a; change d a = (i,j) ↔ e (f a) = (i,j); rw [hd]))

theorem H_shift (d : α → Deg) (c : Deg) :
    H (fun a => c + d a) = weight c * H d := by
  ext j i
  simp only [weight, x, y, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    H, encode, coeff_mk]
  by_cases hi : c.1 ≤ i
  · by_cases hj : c.2 ≤ j
    · rw [ite_eq_left hj, ite_eq_left hi, coeff_mk]
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega)
    · have : IsEmpty {a // c + d a = (i,j)} := ⟨fun a => by
        have h := congrArg Prod.snd a.property; simp only [Prod.snd_add] at h; omega⟩
      simp [hj]
  · have : IsEmpty {a // c + d a = (i,j)} := ⟨fun a => by
      have h := congrArg Prod.fst a.property; simp only [Prod.fst_add] at h; omega⟩
    simp [hi]

theorem H_single (c : Deg) : H (fun _ : Unit => c) = weight c := by
  have he : H (fun _ : Unit => ((0,0) : Deg)) = 1 := by
    ext j i
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst i; subst j
      simp [H, encode]
    all_goals
      have : IsEmpty {a : Unit // ((0,0) : Deg) = (i,j)} :=
        ⟨fun a => by have h := a.property; simp_all⟩
      simp only [H, encode, coeff_mk, Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
      simp [coeff_one, hi, hj]
  simpa [he, show c + ((0,0) : Deg) = c from add_zero c] using H_shift (fun _ : Unit => ((0,0) : Deg)) c

theorem H_sum (d : α → Deg) (e : β → Deg) (hd : LocFin d) (he : LocFin e) :
    H (Sum.elim d e) = H d + H e := by
  ext j i
  have := hd (i,j)
  have := he (i,j)
  simp only [H, encode, coeff_mk, map_add, ← Nat.cast_add, ← Nat.card_sum]
  congr 1
  exact Nat.card_congr (Equiv.subtypeSum (p := fun z => Sum.elim d e z = (i,j)))

theorem lf_sub {d : α → Deg} (hd : LocFin d) (p : α → Prop) :
    LocFin (fun a : Subtype p => d a.1) := by
  intro c
  have := hd c
  exact Finite.of_injective (fun a => (⟨a.val.val,a.property⟩ : {a // d a = c}))
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))

theorem lf_shift {d : α → Deg} (hd : LocFin d) (a : Deg) :
    LocFin (fun i => a + d i) := by
  intro c
  have := hd (c-a)
  exact Finite.of_injective (fun b => (⟨b.val,by have h := b.property; simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at h ⊢; omega⟩ :
    {i // d i = c-a})) fun _ _ h => Subtype.ext (Subtype.mk.inj h)

theorem H_split {d : α → Deg} (hd : LocFin d) (p : α → Prop) :
    H d = H (fun a : Subtype p => d a.val) + H (fun a : {i // ¬p i} => d a.val) := by
  classical
  rw [← H_sum _ _ (lf_sub hd _) (lf_sub hd _)]
  exact (H_congr (Equiv.sumCompl p) (Equiv.sumCompl p).bijective
    (by intro a; cases a <;> rfl)).symm

private abbrev Pairs (n : ℕ) := ↥(Finset.antidiagonal n)
private def decomp (d : α → Deg) (e : β → Deg) (i j : ℕ) :
    {p // times d e p = (i,j)} ≃
      Σ u : Pairs j, Σ v : Pairs i, {a // d a = (v.val.1,u.val.1)} ×
        {b // e b = (v.val.2,u.val.2)} where
  toFun p := by
    have h := p.property
    simp only [times, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
    exact ⟨⟨((d p.val.1).2,(e p.val.2).2), Finset.mem_antidiagonal.mpr h.2⟩,
      ⟨((d p.val.1).1,(e p.val.2).1), Finset.mem_antidiagonal.mpr h.1⟩,
      ⟨p.val.1,rfl⟩,⟨p.val.2,rfl⟩⟩
  invFun p := ⟨(p.2.2.1.val,p.2.2.2.val),by
    simp only [times, p.2.2.1.property, p.2.2.2.property]
    exact Prod.ext (Finset.mem_antidiagonal.mp p.2.1.property)
      (Finset.mem_antidiagonal.mp p.1.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨u,v⟩,h⟩,⟨⟨s,t⟩,g⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    change d a = (s,u) at ha
    change e b = (t,v) at hb
    obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (show ((d a).1, (d a).2) = (s,u) from ha))
    obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (show ((e b).1, (e b).2) = (t,v) from hb))
    rfl

theorem lf_times {d : α → Deg} {e : β → Deg} (hd : LocFin d) (he : LocFin e) :
    LocFin (times d e) := by
  rintro ⟨i,j⟩
  have : ∀ c, Finite {a // d a = c} := hd
  have : ∀ c, Finite {b // e b = c} := he
  exact Finite.of_injective (decomp d e i j) (decomp d e i j).injective

theorem H_times {d : α → Deg} {e : β → Deg} (hd : LocFin d) (he : LocFin e) :
    H (times d e) = H d * H e := by
  have : ∀ c, Finite {a // d a = c} := hd
  have : ∀ c, Finite {b // e b = c} := he
  ext j i
  simp only [H, encode, coeff_mk, coeff_mul, map_sum]
  rw [Nat.card_congr (decomp d e i j)]
  simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  rw [← Finset.sum_coe_sort (Finset.antidiagonal j)]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_coe_sort (Finset.antidiagonal i)]

theorem lf_axis (v : Deg) (h : 0 < v.1 + v.2) : LocFin (axis v) := by
  intro c
  have : Subsingleton {n // axis v n = c} := by
    constructor
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    have he := congrArg (fun x : Deg => x.1 + x.2) (ha.trans hb.symm)
    simp only [axis, ← Nat.add_mul] at he
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left h he)
  infer_instance

theorem H_axis (v : Deg) (h : 0 < v.1 + v.2) :
    H (axis v) * (1 - weight v) = 1 := by
  let f : Unit ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) Nat.succ
  have hf : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) he <;> simp [f] at he ⊢; assumption
    · rintro (_|n)
      · exact ⟨.inl (),rfl⟩
      · exact ⟨.inr n,rfl⟩
  have he : H (Sum.elim (fun _ : Unit => (0 : Deg)) (fun i => v + axis v i)) = H (axis v) := by
    apply H_congr f hf
    rintro (_|n) <;> simp [f, axis, Prod.ext_iff, Nat.mul_succ, add_comm]
  rw [H_sum _ _ (by intro; infer_instance) (lf_shift (lf_axis v h) v),
    H_single, H_shift, show weight 0 = 1 by simp [weight]] at he
  rw [mul_sub, mul_one, mul_comm _ (weight v)]
  exact sub_eq_iff_eq_add.mpr he.symm

end Nakai.Count
