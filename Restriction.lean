module
public import Operators

/-! Restriction detects the exact order of a finite-order operator. -/
@[expose] public section
noncomputable section
namespace Nakai

variable {K S B : Type*} [CommRing K] [CommRing S] [Algebra K S]
    [CommRing B] [Algebra K B] {P : Module.End K S} {Q : Module.End K B}
    {e : B →ₐ[K] S} {m j : ℕ}

/-- A condition on first-order maps alone that detects every symmetric
multiderivation by restriction. -/
def DetectsDerivations (e : B →ₐ[K] S) : Prop :=
  ∀ d : Derivation K S S, (∀ a, d (e a) = 0) → d = 0

def Restricts (e : B →ₐ[K] S) (P : Module.End K S) (Q : Module.End K B) : Prop :=
  ∀ a, P (e a) = e (Q a)

namespace Restricts

theorem delta (h : Restricts e P Q) (b : B) :
    Restricts e (deltaOp K S (e b) P) (deltaOp K B b Q) := by
  intro a
  rw [deltaOp_apply, ← map_mul, h, h, deltaOp_apply, map_sub, map_mul e]

theorem iter (h : Restricts e P Q) (l : List B) :
    Restricts e (iterDelta P (l.map e)) (iterDelta Q l) := by
  induction l generalizing P Q with
  | nil => exact h
  | cons a l ih => exact ih (h.delta a)

theorem top (h : Restricts e P Q) (l : List B) :
    topSymbol P (l.map e) = e (topSymbol Q l) := by
  simpa only [topSymbol, map_one] using h.iter l 1

theorem order (h : Restricts e P Q) (he : Function.Injective e)
    (hp : P ∈ diffOrder K S j) : Q ∈ diffOrder K B j := by
  rw [order_iff_iter_delta]
  intro l hl
  ext a
  apply he
  rw [← h.iter l a, order_iff_iter_delta.mp hp _ (by simpa only [List.length_map] using hl),
    LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Recover the vanishing of a symbol on mixed tuples by replacing one
entry at a time, using only the first-order separation property. -/
theorem mixed (h : Restricts e P Q) (det : DetectsDerivations e)
    (hp : P ∈ diffOrder K S j) (hq : Q ∈ lowerOrder K B j)
    (u : List S) (v : List B) (hl : u.length + v.length = j) :
    topSymbol P (u ++ v.map e) = 0 := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    rw [List.nil_append, h.top]
    have hv : v.length = j := by simpa using hl
    cases j with
    | zero =>
      rw [lowerOrder, Submodule.mem_bot] at hq
      rw [hq, topSymbol, iter_delta_zero, LinearMap.zero_apply, map_zero]
    | succ j =>
      rw [lowerOrder] at hq
      rw [topSymbol, order_iff_iter_delta.mp hq v hv, LinearMap.zero_apply, map_zero]
  | append_singleton u a ih =>
    cases j with
    | zero => simp at hl
    | succ j =>
      obtain ⟨d,hd⟩ := symbol_is_derivation hp u (v.map e) (by
        simp only [List.length_append, List.length_singleton, List.length_map] at hl ⊢
        omega)
      have hz : d = 0 := det d (fun b => by
        rw [← hd]
        exact ih (b::v) (by simp at hl ⊢; omega))
      rw [List.append_assoc, List.singleton_append, hd, hz]
      rfl

theorem lower (h : Restricts e P Q) (det : DetectsDerivations e)
    (hp : P ∈ diffOrder K S j) (hq : Q ∈ lowerOrder K B j) :
    P ∈ lowerOrder K S j := by
  apply (symbol_kernel hp).mp
  funext l
  change topSymbol P l.val = 0
  simpa only [List.map_nil, List.append_nil] using h.mixed det hp hq l.val [] l.property

theorem strict (h : Restricts e P Q) (det : DetectsDerivations e)
    (he : Function.Injective e) (hp : P ∈ diffOrder K S m) (j : ℕ) :
    P ∈ diffOrder K S j ↔ Q ∈ diffOrder K B j := by
  refine ⟨h.order he,fun hq => ?_⟩
  induction m with
  | zero => exact order_mono K S (Nat.zero_le _) hp
  | succ m ih =>
    rcases le_or_gt (m+1) j with hm|hm
    · exact order_mono K S hm hp
    · exact ih (h.lower det hp (order_mono K B (Nat.le_of_lt_succ hm) hq))

theorem zero (h : Restricts e P 0) (det : DetectsDerivations e)
    (he : Function.Injective e) (hp : P ∈ diffOrder K S m) : P = 0 := by
  have hp0 := (h.strict det he hp 0).mpr (Submodule.zero_mem _)
  exact (Submodule.mem_bot _).mp (h.lower det hp0 (Submodule.zero_mem _))

theorem unique (h : Restricts e P Q) (det : DetectsDerivations e)
    (he : Function.Injective e) (hp : P ∈ diffOrder K S m)
    {P' : Module.End K S} (h' : Restricts e P' Q) (hp' : P' ∈ diffOrder K S j) :
    P = P' := by
  have hz : Restricts e (P-P') 0 := by
    intro b
    rw [LinearMap.sub_apply, h b, h' b, sub_self, LinearMap.zero_apply, map_zero]
  exact sub_eq_zero.mp (hz.zero det he ((diffOrder K S (max m j)).sub_mem
    (order_mono _ _ (le_max_left _ _) hp) (order_mono _ _ (le_max_right _ _) hp')))

end Restricts
end Nakai
