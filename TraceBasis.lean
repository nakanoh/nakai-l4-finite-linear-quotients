module

public import TraceDefs
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The invariant bidegrees of the binary dihedral action

In the coordinate monomial basis, the cyclic subgroup selects the balanced
weights. The remaining generator exchanges two balanced monomials up to a
common sign. A two-element orbit contributes one dimension. A fixed
monomial contributes one dimension precisely for positive sign.
-/

@[expose] public section
noncomputable section
namespace Nakai.Dic

variable {k i j : ℕ} {ζ : ℂˣ}

private def reflectQ (w : Quad) : Quad := (w.2.1, w.1, w.2.2.2, w.2.2.1)
private def signQ (w : Quad) : ℂ := (-1:ℂ)^(w.2.1 + w.2.2.2)
private def pairQ (w : Quad) : Observable := quadMon w + signQ w • quadMon (reflectQ w)

private theorem reflect_twice (w : Quad) : reflectQ (reflectQ w) = w := rfl

private theorem reflect_degree (w : Quad) : quadDeg (reflectQ w) = quadDeg w := by
  simp only [quadDeg, reflectQ, Nat.add_comm]

private theorem reflect_balance {w : Quad} (hb : balanced k w) : balanced k (reflectQ w) :=
  Nat.ModEq.symm hb

private theorem sign_even (n : ℕ) (hn : n%2 = 0) : (-1:ℂ)^n = 1 := by
  rw [show n = 2 * (n/2) by omega, pow_mul, neg_sq, one_pow, one_pow]

private theorem sign_odd (n : ℕ) (hn : n%2 = 1) : (-1:ℂ)^n = -1 := by
  rw [show n = 2 * (n/2)+1 by omega, pow_succ, pow_mul, neg_sq, one_pow, one_pow, one_mul]

private theorem reflect_sign {w : Quad} (hb : balanced k w) :
    signQ w * signQ (reflectQ w) = 1 := by
  have h : (w.1 + w.2.2.2)%2 = (w.2.1 + w.2.2.1)%2 :=
    Nat.ModEq.of_dvd (dvd_mul_right 2 k) hb
  unfold signQ reflectQ
  rw [← pow_add]
  apply sign_even
  dsimp
  omega

private theorem reflect_pair {w : Quad} (hb : balanced k w) :
    pairQ w = signQ w • pairQ (reflectQ w) := by
  rw [pairQ, pairQ, smul_add, smul_smul, reflect_sign hb, one_smul, reflect_twice, add_comm]

private theorem swapQ (w : Quad) (p : Phase) :
    quadMon w (swap p) = signQ w * quadMon (reflectQ w) p := by
  simp only [quadMon, swap, tau, Pi.pow_apply, Pi.mul_apply, X, Y, U, V,
    Equiv.coe_fn_mk, signQ, reflectQ, pow_add]
  rw [show -p.1.1 = (-1:ℂ)*p.1.1 by ring,show -p.2.1 = (-1:ℂ)*p.2.1 by ring,
    mul_pow, mul_pow]
  ring

private theorem pair_swap {w : Quad} (hb : balanced k w) (p : Phase) :
    pairQ w (swap p) = pairQ w p := by
  simp only [pairQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, swapQ, ← mul_assoc,
    reflect_sign hb, one_mul, reflect_twice, add_comm]

private theorem diagQ (w : Quad) (a : ℂˣ) (p : Phase) :
    quadMon w (diagonal a p) = (a : ℂ)^(w.1+w.2.2.2) *
      (↑(a⁻¹) : ℂ)^(w.2.1+w.2.2.1) * quadMon w p := by
  simp only [quadMon, diagonal, sigma, Pi.pow_apply, Pi.mul_apply, X, Y, U, V,
    Equiv.coe_fn_mk, inv_inv, pow_add, mul_pow]
  ring

private theorem weightedQ (w : Quad) (ζ : ℂˣ) (n : ℕ) (p : Phase) :
    quadMon w (diagonal (ζ^n) p) =
      (↑(ζ^(w.1+w.2.2.2) * (ζ^(w.2.1+w.2.2.1))⁻¹) : ℂ)^n * quadMon w p := by
  let a := w.1+w.2.2.2
  let b := w.2.1+w.2.2.1
  rw [diagQ, ← Units.val_pow_eq_pow_val (ζ^a * (ζ^b)⁻¹) n, mul_pow, inv_pow,
      ← pow_mul ζ a n, ← pow_mul ζ b n, Nat.mul_comm a, Nat.mul_comm b,
      pow_mul ζ n a, pow_mul ζ n b, ← inv_pow (ζ^n) b, Units.val_mul,
      Units.val_pow_eq_pow_val (ζ^n) a, Units.val_pow_eq_pow_val ((ζ^n)⁻¹) b]

private theorem fixed_diag (hζ : orderOf ζ = 2*k) {w : Quad} (hb : balanced k w)
    (n : ℕ) (p : Phase) : quadMon w (diagonal (ζ^n) p) = quadMon w p := by
  unfold balanced at hb
  rw [← hζ, ← pow_eq_pow_iff_modEq (x := ζ)] at hb
  rw [weightedQ, hb, mul_inv_cancel, Units.val_one, one_pow, one_mul]

private theorem pair_inv (hk : 0 < k) (hζ : orderOf ζ = 2*k) {w : Quad}
    (hb : balanced k w) : invariant ζ (pairQ w) := by
  have hd (n : ℕ) (p : Phase) : pairQ w (diagonal (ζ^n) p) = pairQ w p := by
    simp only [pairQ, Pi.add_apply, Pi.smul_apply, fixed_diag hζ hb,
      fixed_diag hζ (reflect_balance hb)]
  intro g hg p
  obtain ⟨n,rfl | rfl⟩ := (group_normal k hk ζ hζ g).mp hg
  · rw [dual_sigma]
    exact hd n p
  · rw [dual_anti, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (hd n (swap p)).trans (pair_swap hb p)

private def selected (w : Quad) : Prop :=
  w.1 < w.2.1 ∨ w.1 = w.2.1 ∧
    (w.2.2.1 < w.2.2.2 ∨ w.2.2.1 = w.2.2.2 ∧ (w.1 + w.2.2.1)%2 = 0)

private abbrev Valid (k i j : ℕ) (w : Quad) := quadDeg w = (i,j) ∧ balanced k w
private abbrev IndexQ (k i j : ℕ) := {w : Quad // Valid k i j w ∧ selected w}
private def vectors (k i j : ℕ) (a : IndexQ k i j) : Observable := pairQ a.val

private theorem span_pair {w : Quad} (h : Valid k i j w) :
    pairQ w ∈ Submodule.span ℂ (Set.range (vectors k i j)) := by
  by_cases hs : selected w
  · exact Submodule.subset_span ⟨⟨w,h,hs⟩,rfl⟩
  by_cases hr : selected (reflectQ w)
  · rw [reflect_pair h.2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨reflectQ w,⟨(reflect_degree w).trans h.1, reflect_balance h.2⟩,hr⟩,rfl⟩)
  obtain ⟨a,b,c,d⟩ := w
  simp only [selected,reflectQ] at hs hr
  obtain ⟨rfl,rfl,ho⟩ : a=b ∧ c=d ∧ (a+c)%2=1 := by omega
  rw [pairQ, show signQ (a,a,c,c) = -1 from sign_odd _ ho, neg_one_smul,
    show reflectQ (a,a,c,c) = (a,a,c,c) from rfl, add_neg_cancel]
  exact Submodule.zero_mem _


private theorem span_orbitQ (hζ : orderOf ζ = 2*k) {w : Quad} (hw : quadDeg w = (i,j)) :
    orbitSum k ζ (quadMon w) ∈ Submodule.span ℂ (Set.range (vectors k i j)) := by
  let a := w.1 + w.2.2.2
  let b := w.2.1 + w.2.2.1
  let c := (↑(ζ^a * (ζ^b)⁻¹) : ℂ)
  have he : orbitSum k ζ (quadMon w) =
      (∑ n ∈ Finset.range (2*k), c^n) • pairQ w := by
    funext p
    rw [orbitSum, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [weightedQ, weightedQ, ← mul_add, swapQ, pairQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  by_cases h : balanced k w
  · exact Submodule.smul_mem _ _ (span_pair ⟨hw,h⟩)
  have hu : c ≠ 1 := by
    intro he
    apply h
    change a ≡ b [MOD 2*k]
    rw [← hζ, ← pow_eq_pow_iff_modEq (x := ζ)]
    exact mul_inv_eq_one.mp (Units.ext he)
  have hp (m : ℕ) : (ζ^m)^(2*k) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← hζ, pow_orderOf_eq_one, one_pow]
  have hz : ∑ n ∈ Finset.range (2*k), c^n = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hu)
    rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, mul_pow, inv_pow, hp, hp, inv_one,
      one_mul, Units.val_one, sub_self]
  rw [hz, zero_smul]
  exact Submodule.zero_mem _

private theorem spans (hk : 0 < k) (hζ : orderOf ζ = 2*k) (i j : ℕ) :
    Submodule.span ℂ (Set.range (vectors k i j)) = invariantPart ζ i j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,⟨hw,hb⟩,_⟩,rfl⟩
    refine ⟨?_,pair_inv hk hζ hb⟩
    exact (homogeneous i j).add_mem (Submodule.subset_span ⟨w,hw,rfl⟩)
      ((homogeneous i j).smul_mem (signQ w) (Submodule.subset_span
        ⟨reflectQ w, (reflect_degree w).trans hw, rfl⟩))
  · rintro r ⟨hp,hr⟩
    let M := Submodule.span ℂ (Set.range (vectors k i j))
    apply (M.smul_mem_iff (Nat.cast_ne_zero.mpr (show 4*k ≠ 0 by omega) :
        (↑(4*k:ℕ):ℂ) ≠ 0)).mp
    rw [← orbitSum_invariant k hk ζ hζ r hr]
    clear hr
    unfold homogeneous at hp
    induction hp using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨w,hw,rfl⟩ := hr
      exact span_orbitQ hζ hw
    | zero =>
      rw [show orbitSum k ζ 0 = 0 by funext p; simp [orbitSum]]
      exact M.zero_mem
    | add x y _ _ hx hy =>
      have he : orbitSum k ζ (x+y) = orbitSum k ζ x + orbitSum k ζ y := by
        funext p
        rw [Pi.add_apply, orbitSum, orbitSum, orbitSum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        rw [Pi.add_apply, Pi.add_apply]
        ring
      rw [he]; exact M.add_mem hx hy
    | smul a x _ hx =>
      have he : orbitSum k ζ (a • x) = a • orbitSum k ζ x := by
        funext p
        simp only [orbitSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
      rw [he]; exact M.smul_mem a hx

private theorem double_selected {w : Quad} (h : selected w) (hr : selected (reflectQ w)) :
    reflectQ w = w ∧ signQ w = 1 := by
  obtain ⟨a,b,c,d⟩ := w
  simp only [selected,reflectQ] at h hr
  obtain ⟨rfl,rfl,he⟩ : a=b ∧ c=d ∧ (a+c)%2=0 := by omega
  exact ⟨rfl,sign_even _ he⟩

private theorem independent (k i j : ℕ) : LinearIndependent ℂ (vectors k i j) := by
  classical
  rw [linearIndependent_iff']
  intro t c h a ha
  have hs := quadMon_linearIndependent.notMem_span_image
    (show a.val ∉ {b | b ≠ a.val} by simp)
  obtain ⟨L,hnz,hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
  have hzero (b : Quad) (hb : b ≠ a.val) : L (quadMon b) = 0 := by
    have hv : quadMon b ∈ Submodule.span ℂ (quadMon '' {j | j ≠ a.val}) :=
      Submodule.subset_span ⟨b,hb,rfl⟩
    have hm := Submodule.mem_map_of_mem (f := L) hv
    rw [hL] at hm
    exact hm
  have hx := congrArg L h
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hx
  rw [Finset.sum_eq_single_of_mem a ha] at hx
  · refine (mul_eq_zero.mp hx).resolve_right ?_
    rw [vectors,pairQ,map_add,map_smul]
    by_cases e : reflectQ a.val = a.val
    · have hd := double_selected a.property.2 (e.symm ▸ a.property.2)
      rw [e,hd.2,one_smul,← two_mul]
      exact mul_ne_zero two_ne_zero hnz
    · rw [hzero _ e, smul_zero, add_zero]
      exact hnz
  · intro b _ hb
    have hba : b.val ≠ a.val := fun he => hb (Subtype.ext he)
    have hr : reflectQ b.val ≠ a.val := by
      intro he
      have hd := double_selected b.property.2 (show selected (reflectQ b.val) by
        rw [he]; exact a.property.2)
      exact hba (hd.1.symm.trans he)
    rw [vectors,pairQ,map_add,map_smul,hzero _ hba,hzero _ hr,smul_zero,add_zero,mul_zero]


private theorem finite_valid (k i j : ℕ) : Finite {w : Quad // Valid k i j w} := by
  let index : {w : Quad // Valid k i j w} → Fin (i+1) × Fin (j+1) := fun w =>
    have hw := w.property.1
    have hd : w.val.1 + w.val.2.1 = i ∧ w.val.2.2.1 + w.val.2.2.2 = j := Prod.mk.inj hw
    (⟨w.val.1,by omega⟩, ⟨w.val.2.2.1,by omega⟩)
  apply Finite.of_injective index
  rintro ⟨⟨a,b,c,d⟩,h⟩ ⟨⟨a',b',c',d'⟩,h'⟩ e
  have hd : a+b = i ∧ c+d = j := Prod.mk.inj h.1
  have hd' : a'+b' = i ∧ c'+d' = j := Prod.mk.inj h'.1
  have ha : a = a' := congrArg Fin.val (Prod.mk.inj e).1
  have hc : c = c' := congrArg Fin.val (Prod.mk.inj e).2
  apply Subtype.ext
  exact Prod.ext ha (Prod.ext (show b=b' by omega) (Prod.ext hc (show d=d' by omega)))

private theorem split_card (P Q : Quad → Prop) [Finite {w // P w}] :
    Nat.card {w // P w} =
      Nat.card {w // P w ∧ Q w} + Nat.card {w // P w ∧ ¬ Q w} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (fun w : {w // P w} => Q w)),
    Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun w => ¬ Q w))]

private def diagonalQ (w : Quad) : Prop := w.1 = w.2.1 ∧ w.2.2.1 = w.2.2.2

private theorem reflect_valid {w : Quad} (hw : Valid k i j w) :
    Valid k i j (reflectQ w) := ⟨(reflect_degree w).trans hw.1, reflect_balance hw.2⟩

private theorem count_off_diag (k i j : ℕ) :
    Nat.card {w // (Valid k i j w ∧ selected w) ∧ ¬ diagonalQ w} =
      Nat.card {w // (Valid k i j w ∧ ¬ selected w) ∧ ¬ diagonalQ w} := by
  apply Nat.card_congr
  refine ⟨fun w => ⟨reflectQ w, ⟨⟨reflect_valid w.property.1.1, ?_⟩, ?_⟩⟩,
    fun w => ⟨reflectQ w, ⟨⟨reflect_valid w.property.1.1, ?_⟩, ?_⟩⟩,
    fun _ => rfl, fun _ => rfl⟩ <;>
    have hs := w.property.1.2 <;> have hd := w.property.2 <;>
    simp only [selected,diagonalQ,reflectQ] at hs hd ⊢ <;> omega

private def diagonalIndex (i j n : ℕ) :=
  {a : ℕ × ℕ // (2*a.1,2*a.2) = (i,j) ∧ (a.1+a.2)%2 = n}

private theorem count_diag (k i j n : ℕ) (P : Quad → Prop)
    (hp : ∀ a c, P (a,a,c,c) ↔ (a+c)%2 = n) :
    Nat.card {w // (Valid k i j w ∧ P w) ∧ diagonalQ w} =
      Nat.card (diagonalIndex i j n) := by
  apply Nat.card_congr
  refine ⟨fun w => ⟨(w.val.1,w.val.2.2.1), ?_⟩,
    fun a => ⟨(a.val.1,a.val.1,a.val.2,a.val.2),?_⟩,?_,fun _ => rfl⟩
  · obtain ⟨⟨a,b,c,d⟩,⟨⟨hd,_⟩,hs⟩,h⟩ := w
    obtain ⟨rfl,rfl⟩ : a=b ∧ c=d := h
    exact ⟨by simpa only [quadDeg, two_mul] using hd, (hp a c).mp hs⟩
  · obtain ⟨⟨a,c⟩,hd,hs⟩ := a
    exact ⟨⟨⟨by simpa only [quadDeg,two_mul] using hd, Nat.ModEq.refl _⟩, (hp a c).mpr hs⟩,
      rfl,rfl⟩
  · rintro ⟨⟨a,b,c,d⟩,_,h⟩
    obtain ⟨rfl,rfl⟩ : a=b ∧ c=d := h
    rfl

private theorem finite_part (k i j : ℕ) (P : Quad → Prop) :
    Finite {w // Valid k i j w ∧ P w} := by
  let := finite_valid k i j
  exact Finite.of_injective
    (fun w => (⟨w.val,w.property.1⟩ : {w // Valid k i j w}))
    (fun _ _ h => Subtype.ext (congrArg (fun b : {w // Valid k i j w} => b.val) h))

/-- The dimension of every true invariant bidegree, computed from balanced
exponents and signed fixed monomials. The identity is integral. -/
theorem invariant_trace (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) (i j : ℕ) :
    2 * Module.finrank ℂ (invariantPart ζ i j) +
      Nat.card {a : ℕ × ℕ // (2*a.1, 2*a.2) = (i,j) ∧ (a.1+a.2)%2 = 1} =
    Nat.card {w : Quad // quadDeg w = (i,j) ∧ balanced k w} +
      Nat.card {a : ℕ × ℕ // (2*a.1, 2*a.2) = (i,j) ∧ (a.1+a.2)%2 = 0} := by
  let := finite_valid k i j
  let := finite_part k i j selected
  let := finite_part k i j (fun w => ¬ selected w)
  let : Fintype (IndexQ k i j) := Fintype.ofFinite _
  rw [← spans hk hζ i j, finrank_span_eq_card (independent k i j),
    ← Nat.card_eq_fintype_card]
  change 2 * Nat.card {w // Valid k i j w ∧ selected w} + Nat.card (diagonalIndex i j 1) =
    Nat.card {w // Valid k i j w} + Nat.card (diagonalIndex i j 0)
  rw [split_card (Valid k i j) selected,
    split_card (fun w => Valid k i j w ∧ selected w) diagonalQ,
    split_card (fun w => Valid k i j w ∧ ¬ selected w) diagonalQ,
    count_off_diag, count_diag k i j 0 selected (by
      intro a c; simp [selected]),
    count_diag k i j 1 (fun w => ¬ selected w) (by
      intro a c; simp [selected])]
  omega

end Nakai.Dic
end
