module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find

/-!
# The raising and lowering argument of §3.3

The hypotheses are the degree rules, the boundary equations, and one
commutator equation. In particular no rank or injectivity is assumed.
-/

@[expose] public section
namespace Nakai
noncomputable section

variable (F M : Type*) [Field F] [AddCommGroup M] [Module F M]

structure EulerSystem where
  n : ℕ
  pos : 0 < n
  piece : ℕ → ℕ → Submodule F M
  E : M →ₗ[F] M
  D : M →ₗ[F] M
  up : ∀ a j x, x ∈ piece a j → E x ∈ piece (a+1) (j+1)
  down : ∀ a j x, x ∈ piece (a+1) (j+1) → D x ∈ piece a j
  boundary : ∀ a j x, x ∈ piece a j → min a j = 0 → D x = 0
  comm : ∀ a j x, x ∈ piece a j → D (E x) = E (D x) + (n+a+j) • x

namespace EulerSystem
variable {F M} (T : EulerSystem F M) {a j r : ℕ} {x : M}

theorem iterate_mem (hx : x ∈ T.piece a j) (hr : r ≤ min a j) :
    T.D^[r] x ∈ T.piece (a-r) (j-r) := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    apply T.down
    rw [show a-r.succ+1 = a-r by omega, show j-r.succ+1 = j-r by omega]
    exact ih (by omega)

theorem last_zero (hx : x ∈ T.piece a j) : T.D^[min a j+1] x = 0 := by
  rw [Function.iterate_succ_apply']
  exact T.boundary _ _ _ (T.iterate_mem hx le_rfl) (by omega)

/-- The formula is indexed by r+1, so that its final term always has a
nonnegative iteration index. -/
theorem iterated_commutator (hx : x ∈ T.piece a j) (hr : r ≤ min a j) :
    T.D^[r+1] (T.E x) =
      T.E (T.D^[r+1] x) + ((r+1)*(T.n+a+j-r)) • T.D^[r] x := by
  induction r with
  | zero =>
    simp only [zero_add, Function.iterate_zero_apply, Function.iterate_one, Nat.sub_zero, one_mul]
    exact T.comm a j x hx
  | succ r ih =>
    rw [Function.iterate_succ_apply' (n := r+1), ih (by omega), map_add,
      T.comm _ _ _ (T.iterate_mem hx hr), map_nsmul, add_assoc,
      ← Function.iterate_succ_apply' (f := T.D) (n := r+1), ← Function.iterate_succ_apply' (f := T.D) (n := r), ← add_smul]
    have h : T.n+(a-(r+1))+(j-(r+1)) + (r+1)*(T.n+a+j-r) =
        (r+1+1)*(T.n+a+j-(r+1)) := by
      rw [show T.n+a+j-r = (T.n+a+j-(r+1))+1 by omega, mul_add, mul_one,
        add_mul (r+1) 1, one_mul]
      omega
    rw [h]

variable [CharZero F]

/-- The descending argument works even when only the lowered image is zero. -/
theorem lowered_raised_kernel (hx : x ∈ T.piece a j) (h : T.D (T.E x) = 0) : x = 0 := by
  have itz (r : ℕ) : T.D^[r] 0 = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have go (r : ℕ) (hr : r ≤ min a j + 1) (hz : T.D^[r] x = 0) : x = 0 := by
    induction r with
    | zero => exact hz
    | succ r ih =>
      have e := T.iterated_commutator hx (show r ≤ min a j by omega)
      rw [Function.iterate_succ_apply, h, itz, hz, map_zero, zero_add,
        ← Nat.cast_smul_eq_nsmul F] at e
      have hpos := T.pos
      have hne : ((↑((r+1)*(T.n+a+j-r)) : F)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact ih (by omega) ((smul_eq_zero.mp e.symm).resolve_left hne)
  exact go _ le_rfl (T.last_zero hx)

def raiseMap (a j : ℕ) : T.piece a j →ₗ[F] T.piece (a+1) (j+1) :=
  T.E.restrict (T.up a j)

def lowerMap (a j : ℕ) : T.piece (a+1) (j+1) →ₗ[F] T.piece a j :=
  T.D.restrict (T.down a j)

theorem composite_injective (a j : ℕ) :
    Function.Injective ((T.lowerMap a j).comp (T.raiseMap a j)) := by
  intro x y eq
  have h : T.D (T.E x.val) = T.D (T.E y.val) := congrArg Subtype.val eq
  apply Subtype.ext
  exact sub_eq_zero.mp (T.lowered_raised_kernel ((T.piece a j).sub_mem x.property y.property)
    (by rw [map_sub, map_sub, h, sub_self]))

theorem raise_injective (a j : ℕ) : Function.Injective (T.raiseMap a j) :=
  fun _ _ h => T.composite_injective a j (congrArg (T.lowerMap a j) h)

theorem split (a j : ℕ) [FiniteDimensional F (T.piece a j)] :
    IsCompl (T.raiseMap a j).range (T.lowerMap a j).ker := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
  constructor
  · rintro _ ⟨x,rfl⟩ h
    have hx : x = 0 := T.composite_injective a j
      ((LinearMap.mem_ker.mp h).trans (map_zero _).symm)
    rw [hx, map_zero]
  · apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective
      (T.composite_injective a j) (T.lowerMap a j y)
    change T.lowerMap a j (T.raiseMap a j x) = _ at hx
    refine Submodule.mem_sup.mpr ⟨_, ⟨x,rfl⟩, y - T.raiseMap a j x, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hx, sub_self]
    · rw [add_comm (T.raiseMap a j x), sub_add_cancel]

/-- A nonzero bidegree propagates by simultaneous shifts. -/
theorem no_gaps (h : Nontrivial (T.piece a j)) (d : ℕ) :
    Nontrivial (T.piece (a+d) (j+d)) := by
  induction d with
  | zero => exact h
  | succ d ih => exact (T.raise_injective (a+d) (j+d)).nontrivial

def occurs (j : ℕ) : Prop := ∃ a, Nontrivial (T.piece a j)

theorem occurs_mono {k : ℕ} (h : T.occurs j) (hk : j ≤ k) : T.occurs k := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ⟨a+d, T.no_gaps ha d⟩

/-- A bounded witness and vanishing in orders zero and one give a complete
threshold, without any finite-dimensional assumption on the pieces. -/
theorem threshold {m : ℕ} (hm : T.occurs m) (h0 : ¬ T.occurs 0) (h1 : ¬ T.occurs 1) :
    ∃ δ, 2 ≤ δ ∧ δ ≤ m ∧ ∀ k, T.occurs k ↔ δ ≤ k := by
  classical
  have h : ∃ i, T.occurs i := ⟨m, hm⟩
  have hd := Nat.find_spec h
  refine ⟨Nat.find h, ?_, Nat.find_min' h hm,
    fun _ => ⟨fun hk => Nat.find_min' h hk, T.occurs_mono hd⟩⟩
  by_contra! hlt
  rcases show Nat.find h = 0 ∨ Nat.find h = 1 by omega with he | he
  · exact h0 (he ▸ hd)
  · exact h1 (he ▸ hd)

end EulerSystem
end
end Nakai
