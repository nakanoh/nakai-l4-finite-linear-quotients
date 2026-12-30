module
public import Bigraded
public import TraceDefs

/-! Diagonal weight sums by moving one exponent between the two coordinates. -/
@[expose] public section
noncomputable section
namespace Nakai.Count

def ex : Deg := (1,0)
def ey : Deg := (0,1)
def grid := times (axis ex) (axis ey)
theorem lf_grid : LocFin grid :=
  lf_times (lf_axis ex (by decide)) (lf_axis ey (by decide))
@[simp] theorem grid_eq (p : ℕ × ℕ) : grid p = p := by
  simp [grid, times, axis, ex, ey]
@[simp] theorem weight_ex : weight ex = x := by simp [weight, ex]
@[simp] theorem weight_ey : weight ey = y := by simp [weight, ey]

variable {α : Type}

abbrev Row (P : ℕ → α → Prop) := {a : (ℕ × ℕ) × α // P (a.1.1+a.1.2) a.2}
abbrev Edge (P : ℕ → α → Prop) := {a : ℕ × α // P a.1 a.2}

def rowDeg (P : ℕ → α → Prop) (d : α → Deg) (a : Row P) :=
  times grid d a.val
def edgeDeg (P : ℕ → α → Prop) (d : α → Deg) (v : Deg) (a : Edge P) :=
  times (axis v) d a.val

def decrX (P : ℕ → α → Prop) : Edge P ⊕ Row (fun i b => P (i+1) b) → Row P
  | .inl ⟨(r,b),h⟩ => ⟨((0,r),b), by simpa using h⟩
  | .inr ⟨((q,r),b),h⟩ => ⟨((q+1,r),b),by simpa [Nat.add_right_comm q 1 r] using h⟩

def decrY (P : ℕ → α → Prop) : Edge P ⊕ Row (fun i b => P (i+1) b) → Row P
  | .inl ⟨(q,b),h⟩ => ⟨((q,0),b),h⟩
  | .inr ⟨((q,r),b),h⟩ => ⟨((q,r+1),b),h⟩

theorem decrX_bij (P : ℕ → α → Prop) : Function.Bijective (decrX P) := by
  constructor
  · rintro (⟨⟨a,b⟩,h⟩|⟨⟨⟨q,r⟩,b⟩,h⟩) (⟨⟨c,d⟩,g⟩|⟨⟨⟨u,v⟩,d⟩,g⟩) <;> simp [decrX]
  · rintro ⟨⟨⟨_|q,r⟩,b⟩,h⟩
    · exact ⟨.inl ⟨(r,b),by simpa using h⟩,rfl⟩
    · exact ⟨.inr ⟨((q,r),b),by simpa [Nat.add_right_comm q 1 r] using h⟩,rfl⟩

theorem decrY_bij (P : ℕ → α → Prop) : Function.Bijective (decrY P) := by
  constructor
  · rintro (⟨⟨a,b⟩,h⟩|⟨⟨⟨q,r⟩,b⟩,h⟩) (⟨⟨c,d⟩,g⟩|⟨⟨⟨u,v⟩,d⟩,g⟩) <;> simp [decrY]
  · rintro ⟨⟨⟨q,_|r⟩,b⟩,h⟩
    · exact ⟨.inl ⟨(q,b),h⟩,rfl⟩
    · exact ⟨.inr ⟨((q,r),b),h⟩,rfl⟩

theorem split_row (P : ℕ → α → Prop) {d : α → Deg} (hd : LocFin d) :
    (x-y)*H (rowDeg P d) = x*H (edgeDeg P d ex) - y*H (edgeDeg P d ey) := by
  let D := rowDeg (fun i b => P (i+1) b) d
  have hD : LocFin D := lf_sub (lf_times lf_grid hd) _
  have he (v : Deg) (hv : 0 < v.1 + v.2) : LocFin (edgeDeg P d v) :=
    lf_sub (lf_times (lf_axis v hv) hd) _
  have h1 : H (rowDeg P d) = H (edgeDeg P d ey) + x * H D := by
    rw [← weight_ex, ← H_shift, ← H_sum _ _ (he ey (by decide)) (lf_shift hD ex)]
    symm
    apply H_congr _ (decrX_bij P)
    rintro (⟨⟨a,b⟩,h⟩|⟨⟨⟨q,r⟩,b⟩,h⟩) <;>
      simp [D, rowDeg, edgeDeg, decrX, times, axis, ex, ey, Prod.ext_iff]; omega
  have h2 : H (rowDeg P d) = H (edgeDeg P d ex) + y * H D := by
    rw [← weight_ey, ← H_shift, ← H_sum _ _ (he ex (by decide)) (lf_shift hD ey)]
    symm
    apply H_congr _ (decrY_bij P)
    rintro (⟨⟨a,b⟩,h⟩|⟨⟨⟨q,r⟩,b⟩,h⟩) <;>
      simp [D, rowDeg, edgeDeg, decrY, times, axis, ex, ey, Prod.ext_iff]; omega
  rw [sub_mul, h2, show H (edgeDeg P d ey) = H (rowDeg P d) - x * H D from
    eq_sub_of_add_eq h1.symm, h2]
  ring

def matchPair (d : ℕ) (a : ℕ) (b : ℕ × ℕ) : Prop := a ≡ b.1 + b.2 [MOD d]
def matchOne (d : ℕ) (b a : ℕ) : Prop := b ≡ a [MOD d]
def diagonalCount (k : ℕ) := H (fun p : {a // Dic.balanced k a} => Dic.quadDeg p.val)

theorem diagonal_eq (k : ℕ) :
    diagonalCount k = H (rowDeg (matchPair (2*k)) grid) := by
  let f : {a // Dic.balanced k a} → Row (matchPair (2*k)) :=
    fun ⟨⟨a,b,c,d⟩,h⟩ => ⟨((a,d),b,c),h⟩
  apply H_congr f
  · constructor
    · rintro ⟨⟨a,b,c,d⟩,h⟩ ⟨⟨a',b',c',d'⟩,h'⟩ e
      have e1 := Subtype.mk.inj e
      simp at e1
      simp [e1]
    · rintro ⟨⟨⟨a,d⟩,b,c⟩,h⟩
      exact ⟨⟨(a,b,c,d),h⟩,rfl⟩
  · rintro ⟨⟨a,b,c,d⟩,h⟩
    simp [rowDeg, f, times, Dic.quadDeg, add_comm]

theorem exchange (d : ℕ) (v : Deg) :
    H (edgeDeg (matchPair d) grid v) = H (rowDeg (matchOne d) (axis v)) := by
  let f : Edge (matchPair d) → Row (matchOne d) :=
    fun ⟨a,h⟩ => ⟨a.swap, Nat.ModEq.symm h⟩
  apply H_congr f
  · constructor
    · exact fun _ _ he => Subtype.ext (Prod.swap_injective (Subtype.mk.inj he))
    · rintro ⟨⟨b,a⟩,h⟩
      exact ⟨⟨(a,b),Nat.ModEq.symm h⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,h⟩
    simp [f, edgeDeg, rowDeg, times, add_comm]

end Nakai.Count
