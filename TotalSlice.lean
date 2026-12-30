module

public import StandardSlice
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Removing the point-degree grading

At fixed covector degree take the vector space of all finite sums of invariant
bihomogeneous polynomials, modulo the intersection with the product algebra.
The equations below use a genuine quotient of spaces of functions. In the
presence of a polynomial encoding the dimension differences, the quotient is
finite dimensional and its dimension is exactly evaluation at one.
-/

@[expose] public section
noncomputable section
namespace Nakai.Dic
open Module

/-- Invariant polynomial symbols of order j, allowing arbitrary coefficient degree. -/
def orderSymbols (ζ : ℂˣ) (j : ℕ) : Submodule ℂ Observable :=
  ⨆ i, invariantPart ζ i j

/-- The actual symbol-space quotient by the degree-j part of the product algebra. -/
abbrev SymbolQuotient (ζ : ℂˣ) (j : ℕ) :=
  (orderSymbols ζ j) ⧸ (symbolAlgebra ζ).toSubmodule.comap (orderSymbols ζ j).subtype

abbrev prodSpace (ζ : ℂˣ) := (symbolAlgebra ζ).toSubmodule

def block (ζ : ℂˣ) (j i : ℕ) :
    Submodule ℂ (Observable ⧸ prodSpace ζ) :=
  (invariantPart ζ i j).map (prodSpace ζ).mkQ

theorem invFinite (ζ : ℂˣ) (i j : ℕ) :
    FiniteDimensional ℂ (invariantPart ζ i j) := by
  let m : Fin (i+1) × Fin (j+1) → Observable := fun ab =>
    quadMon (ab.1.val,i-ab.1.val,ab.2.val,j-ab.2.val)
  have hm : homogeneous i j ≤ Submodule.span ℂ (Set.range m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b,c,d⟩,he,rfl⟩
    simp only [quadDeg,Prod.mk.injEq] at he
    refine Submodule.subset_span ⟨(⟨a,by omega⟩,⟨c,by omega⟩),?_⟩
    change quadMon (a,i-a,c,j-c) = _
    rw [show i-a = b by omega, show j-c = d by omega]
  have hl : invariantPart ζ i j ≤ homogeneous i j := fun _ h => h.1
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range m)
  exact FiniteDimensional.of_injective (Submodule.inclusion (hl.trans hm))
    (Submodule.inclusion_injective _)

theorem blockFinite (ζ : ℂˣ) (j i : ℕ) : FiniteDimensional ℂ (block ζ j i) := by
  have := invFinite ζ i j
  unfold block
  infer_instance

theorem rankBlock (ζ : ℂˣ) (j i : ℕ) :
    finrank ℂ (block ζ j i) + finrank ℂ ↥(prodSpace ζ ⊓ homogeneous i j) =
      finrank ℂ (invariantPart ζ i j) := by
  have := invFinite ζ i j
  have h := ((prodSpace ζ).mkQ.comp (invariantPart ζ i j).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  have he : invariantPart ζ i j ⊓ prodSpace ζ = prodSpace ζ ⊓ homogeneous i j := by
    apply le_antisymm
    · exact fun _ hx => ⟨hx.2,hx.1.1⟩
    · exact fun f hf => ⟨⟨hf.2,invariant_of_mem_symbolAlgebra ζ f hf.1⟩,hf.1⟩
  rw [he] at h
  exact h

private theorem quotientEquiv (ζ : ℂˣ) (j : ℕ) :
    Nonempty (SymbolQuotient ζ j ≃ₗ[ℂ] ↥(⨆ i, block ζ j i)) := by
  let f := (prodSpace ζ).mkQ.comp (orderSymbols ζ j).subtype
  have hk : (prodSpace ζ).comap (orderSymbols ζ j).subtype = f.ker := by
    unfold f
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : f.range = ⨆ i, block ζ j i := by
    unfold f
    rw [LinearMap.range_comp, Submodule.range_subtype, orderSymbols, Submodule.map_iSup]
    rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))⟩

/-- Separation of a degree from any finite set of other degrees persists
after taking the quotient by generated symbols. -/
private theorem blockDisjoint (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (j i : ℕ) (s : Finset ℕ) (hi : i ∉ s) :
    Disjoint (block ζ j i) (s.sup (block ζ j)) := by
  let D := {w : Quad | quadDeg w = (i,j)}
  let T := Submodule.span ℂ (quadMon '' Dᶜ)
  have ht : Disjoint (homogeneous i j) T := by
    have he : homogeneous i j = Submodule.span ℂ (quadMon '' D) := by
      unfold homogeneous
      congr 1
      ext x
      exact ⟨fun ⟨w,hw,h⟩ => ⟨w,hw,h.symm⟩, fun ⟨w,hw,h⟩ => ⟨w,hw,h.symm⟩⟩
    rw [he]
    exact quadMon_linearIndependent.disjoint_span_image disjoint_compl_right
  have hoff (a b : ℕ) (hne : (a,b) ≠ (i,j)) : homogeneous a b ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hb,rfl⟩
    refine Submodule.subset_span ⟨w,?_,rfl⟩
    change quadDeg w ≠ (i,j)
    rwa [hb]
  have hp : prodSpace ζ ≤ (prodSpace ζ ⊓ homogeneous i j) ⊔ T := by
    have hspan : prodSpace ζ = Submodule.span ℂ (Set.range (standardValue k)) := by
      rw [standard_span k hk, ← symbolAlgebra_eq_generated k hk ζ hζ]
    refine hspan.le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨w,rfl⟩
    have hw := standard_homogeneous k w
    by_cases h : standardDeg k w = (i,j)
    · rw [h] at hw
      exact Submodule.mem_sup_left ⟨hspan.ge (Submodule.subset_span ⟨w,rfl⟩),hw⟩
    · exact Submodule.mem_sup_right (hoff _ _ h hw)
  have hs : s.sup (block ζ j) ≤ T.map (prodSpace ζ).mkQ := by
    apply Finset.sup_le
    intro a ha
    have hne : (a,j) ≠ (i,j) := by
      intro e
      have h : a = i := congrArg Prod.fst e
      exact hi (h ▸ ha)
    exact Submodule.map_mono (fun _ h => hoff a j hne h.1)
  refine Disjoint.mono_right hs (Submodule.disjoint_def.mpr ?_)
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hxy : x-y ∈ prodSpace ζ := (Submodule.Quotient.eq _).mp he.symm
  obtain ⟨u,hu,v,hv,heq⟩ := Submodule.mem_sup.mp (hp hxy)
  have hu' : x-u ∈ homogeneous i j := (homogeneous i j).sub_mem hx.1 hu.2
  have hv' : x-u ∈ T := by
    have : x-u = y+v := by rw [← sub_add_cancel x y, ← heq]; abel
    rw [this]
    exact T.add_mem hy hv
  have he' := sub_eq_zero.mp (Submodule.disjoint_def.mp ht _ hu' hv')
  rw [he',Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hu.1

private theorem finiteBlocks (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (j : ℕ) (s : Finset ℕ) :
    FiniteDimensional ℂ ↥(s.sup (block ζ j)) ∧
    finrank ℂ ↥(s.sup (block ζ j)) = ∑ i ∈ s, finrank ℂ (block ζ j i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,finrank_bot,Finset.sum_empty]; exact ⟨inferInstance,rfl⟩
  | @insert i s hi ih =>
    obtain ⟨hfin,hd⟩ := ih
    have := blockFinite ζ j i
    have hc := Submodule.finrank_sup_add_finrank_inf_eq (block ζ j i) (s.sup (block ζ j))
    rw [(blockDisjoint k hk ζ hζ j i s hi).eq_bot,finrank_bot,add_zero,hd] at hc
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact ⟨inferInstance,hc⟩

/-- A polynomial with the dimension differences as coefficients computes
the dimension of the entire order-j symbol quotient by evaluation at one. -/
theorem total_slice (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (j : ℕ) (p : Polynomial ℚ)
    (hc : ∀ i, p.coeff i =
      (finrank ℂ (invariantPart ζ i j) : ℚ) -
      (finrank ℂ ↥((symbolAlgebra ζ).toSubmodule ⊓ homogeneous i j) : ℚ)) :
    FiniteDimensional ℂ (SymbolQuotient ζ j) ∧
    (finrank ℂ (SymbolQuotient ζ j) : ℚ) = p.eval 1 := by
  have hb (i : ℕ) : p.coeff i = (finrank ℂ (block ζ j i) : ℚ) := by
    rw [hc,sub_eq_iff_eq_add]
    have h := congrArg (fun n : ℕ => (n:ℚ)) (rankBlock ζ j i).symm
    simpa only [Nat.cast_add,prodSpace] using h
  have he : (⨆ i, block ζ j i) = p.support.sup (block ζ j) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases hi : i ∈ p.support
      · exact Finset.le_sup hi
      · rw [Polynomial.mem_support_iff,not_not,hb,Nat.cast_eq_zero] at hi
        have := blockFinite ζ j i
        rw [Submodule.finrank_eq_zero.mp hi]
        exact bot_le
    · exact Finset.sup_le (fun i _ => le_iSup (block ζ j) i)
  obtain ⟨e⟩ := quotientEquiv ζ j
  let E := e.trans (LinearEquiv.ofEq _ _ he)
  obtain ⟨hf,hd⟩ := finiteBlocks k hk ζ hζ j p.support
  refine ⟨E.symm.finiteDimensional,?_⟩
  rw [E.finrank_eq,hd,Polynomial.eval_eq_sum,Polynomial.sum_def]
  simp only [Nat.cast_sum,hb,one_pow,mul_one]


/-- Polynomial functions of covector degree j, with no restriction on the
degrees of the point coordinates. -/
def covectorDegree (j : ℕ) : Submodule ℂ Observable :=
  Submodule.span ℂ (Set.range (fun w : {w : Quad // (quadDeg w).2 = j} => quadMon w.val))

private def dilate (t : ℂ) (p : Phase) : Phase := ((t*p.1.1,t*p.1.2),p.2)

private theorem dilate_comm (ζ : ℂˣ) (g : Equiv.Perm (ℂ × ℂ)) (hg : g ∈ group ζ)
    (t : ℂ) (p : Phase) :
    dilate t (g p.1,dual g p.2) = (g (dilate t p).1,dual g (dilate t p).2) := by
  suffices hc : ∀ v : ℂ × ℂ, (t*(g v).1,t*(g v).2) = g (t*v.1,t*v.2) by
    exact Prod.ext (hc p.1) rfl
  unfold group at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · intro v
      simp only [sigma, Equiv.coe_fn_mk, Prod.mk.injEq]
      constructor <;> ring
    · intro v
      simp [tau]
  | one => intro v; rfl
  | mul a b _ _ ha hb =>
    intro v
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ha,hb]
  | inv a _ ha =>
    intro v
    apply a.injective
    rw [← ha]
    simp

private theorem group_by_degree {I : Type*} (s : Finset I) (f : I → Observable)
    (n : I → ℕ) (ζ : ℂˣ)
    (hf : ∀ i t p, f i (dilate t p) = f i p * t^(n i))
    (h : invariant ζ (∑ i ∈ s, f i)) (d : ℕ) :
    invariant ζ (∑ i ∈ s with n i = d, f i) := by
  intro g hg p
  let F (q : Phase) := ∑ i ∈ s, Polynomial.C (f i q) * Polynomial.X^(n i)
  have he (q : Phase) (t : ℂ) : (F q).eval t = (∑ i ∈ s, f i) (dilate t q) := by
    simp only [F,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,Finset.sum_apply,hf]
  have hcoeff (q : Phase) : (F q).coeff d = (∑ i ∈ s with n i = d, f i) q := by
    simp only [F,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
      Finset.sum_apply,Finset.sum_filter,eq_comm]
  have hid : F (g p.1,dual g p.2) = F p := by
    have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    apply Polynomial.funext
    intro t
    rw [he,he,dilate_comm ζ g hg,h g hg]
  rw [← hcoeff,← hcoeff,hid]

/-- Taking invariants commutes with collecting all point degrees at a fixed
covector degree. In particular the numerator of the quotient imposes
invariance on the whole polynomial, equivalently on its homogeneous pieces. -/
theorem orderSymbols_iff (ζ : ℂˣ) (j : ℕ) (f : Observable) :
    f ∈ orderSymbols ζ j ↔ f ∈ covectorDegree j ∧ invariant ζ f := by
  constructor
  · intro h
    unfold orderSymbols at h
    refine Submodule.iSup_induction _ (motive := fun y => y ∈ covectorDegree j ∧ invariant ζ y)
      h ?_ ⟨Submodule.zero_mem _,fun _ _ _ => rfl⟩ ?_
    · intro i a ha
      have hl : homogeneous i j ≤ covectorDegree j := by
        apply Submodule.span_le.mpr
        rintro _ ⟨w,hw,rfl⟩
        exact Submodule.subset_span ⟨⟨w, congrArg Prod.snd hw⟩,rfl⟩
      exact ⟨hl ha.1,ha.2⟩
    · intro a b ha hb
      exact ⟨Submodule.add_mem _ ha.1 hb.1,fun g hg p =>
        congrArg₂ (· + ·) (ha.2 g hg p) (hb.2 g hg p)⟩
  · rintro ⟨ha,hf⟩
    unfold covectorDegree at ha
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
    let I := {w : Quad // (quadDeg w).2 = j}
    let A (w : I) := c w • quadMon w.val
    let n (w : I) := (quadDeg w.val).1
    have hs (w : I) (t : ℂ) (p : Phase) :
        A w (dilate t p) = A w p * t^(n w) := by
      simp only [A,quadMon,n,quadDeg,dilate,Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,
        smul_eq_mul,X,Y,U,V,mul_pow,pow_add]
      ring
    change (∑ w ∈ c.support, A w) ∈ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := n)
      (t := c.support.image n) (fun w hw => Finset.mem_image_of_mem n hw) A]
    refine Submodule.sum_mem _ ?_
    intro d _
    apply Submodule.mem_iSup_of_mem d
    refine ⟨Submodule.sum_mem _ ?_, group_by_degree c.support A n ζ hs hf d⟩
    intro w hw
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨w.val,Prod.ext (Finset.mem_filter.mp hw).2 w.property,rfl⟩)

end Nakai.Dic
