module

public import Independent
public import TraceDefs

/-!
# Dimension of the actual product algebra in each bidegree

The standard words are homogeneous. Independence of the coordinate monomials
separates any one bidegree from all other bidegrees at once. Thus intersection
with the prescribed homogeneous piece retains precisely the standard words
of that bidegree.
-/

@[expose] public section
noncomputable section
namespace Nakai.Dic

private theorem hom_mul {i j a b : ℕ} {f g : Observable}
    (hf : f ∈ homogeneous i j) (hg : g ∈ homogeneous a b) :
    f*g ∈ homogeneous (i+a) (j+b) := by
  have hl : homogeneous i j * homogeneous a b ≤ homogeneous (i+a) (j+b) := by
    unfold homogeneous
    rw [Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨⟨p,q,r,s⟩,hw,rfl⟩,_,⟨⟨t,u,v,w⟩,hw',rfl⟩,rfl⟩
    refine Submodule.subset_span ⟨(p+t,q+u,r+v,s+w),?_,?_⟩
    · simp only [quadDeg,Prod.mk.injEq] at hw hw' ⊢
      omega
    · simp only [quadMon,pow_add]
      ring
  exact hl (Submodule.mul_mem_mul hf hg)

private theorem hom_basic (a b c d : ℕ) :
    X^a * Y^b * U^c * V^d ∈ homogeneous (a+b) (c+d) :=
  Submodule.subset_span ⟨(a,b,c,d),rfl,rfl⟩

private theorem hom_pow {i j : ℕ} {f : Observable}
    (hf : f ∈ homogeneous i j) (n : ℕ) : f^n ∈ homogeneous (i*n) (j*n) := by
  induction n with
  | zero => simpa using hom_basic 0 0 0 0
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact hom_mul ih hf

private theorem forms_homogeneous (k : ℕ) :
    let a := forms k X Y U V
    a.z ∈ homogeneous (2*k+1) 1 ∧ a.h ∈ homogeneous (2*k+2) 0 ∧
    a.p ∈ homogeneous (2*k-1) 1 ∧ a.q ∈ homogeneous 3 1 ∧
    a.e ∈ homogeneous 1 1 ∧ a.g ∈ homogeneous 4 0 ∧ a.f ∈ homogeneous (2*k) 0 := by
  have hx (n : ℕ) : X^n ∈ homogeneous n 0 := by simpa using hom_basic n 0 0 0
  have hy (n : ℕ) : Y^n ∈ homogeneous n 0 := by simpa using hom_basic 0 n 0 0
  have hX : X ∈ homogeneous 1 0 := by simpa using hx 1
  have hY : Y ∈ homogeneous 1 0 := by simpa using hy 1
  have hU : U ∈ homogeneous 0 1 := by simpa using hom_basic 0 0 1 0
  have hV : V ∈ homogeneous 0 1 := by simpa using hom_basic 0 0 0 1
  have hs {f : Observable} (hf : f ∈ homogeneous (2*k) 0) :
      (2*(k:Observable)+1)*f ∈ homogeneous (2*k) 0 := by
    simpa only [Algebra.smul_def,map_add,map_mul,map_natCast,map_ofNat,map_one] using
      (homogeneous (2*k) 0).smul_mem (2*(k:ℂ)+1) hf
  have hu := hom_mul (hom_mul hX ((homogeneous (2*k) 0).sub_mem (hx (2*k))
    (hs (hy (2*k))))) hU
  have hv := hom_mul (hom_mul hY ((homogeneous (2*k) 0).sub_mem (hs (hx (2*k)))
    (hy (2*k)))) hV
  have hz := (homogeneous (1+2*k) 1).sub_mem hu hv
  have hh := hom_mul (hom_mul hX hY) ((homogeneous (2*k) 0).sub_mem (hx (2*k)) (hy (2*k)))
  have hp₁ := hom_mul (hy (2*k-1)) hU
  have hp₂ := hom_mul (hx (2*k-1)) hV
  have hp := (homogeneous (2*k-1) 1).sub_mem hp₁ hp₂
  have hq₁ := hom_mul (hom_mul (hx 2) hY) hU
  have hq₂ := hom_mul (hom_mul hX (hy 2)) hV
  have hq := (homogeneous 3 1).sub_mem hq₁ hq₂
  have he₁ := hom_mul hX hU
  have he₂ := hom_mul hY hV
  have he := (homogeneous 1 1).add_mem he₁ he₂
  have hg := hom_mul (hx 2) (hy 2)
  have hf := (homogeneous (2*k) 0).add_mem (hx (2*k)) (hy (2*k))
  rw [Nat.add_comm 1 (2*k)] at hz
  rw [Nat.add_comm (1+1) (2*k)] at hh
  exact ⟨hz,hh,hp,hq,he,hg,hf⟩

/-- Rule for the actual point and covector degrees of a standard word. -/
theorem standard_homogeneous (k : ℕ) (w : StandardWord) :
    standardValue k w ∈ homogeneous (standardDeg k w).1 (standardDeg k w).2 := by
  obtain ⟨hz,hh,hp,hq,he,hg,hf⟩ := forms_homogeneous k
  simpa only [standardValue, mon, standardDeg, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
    Nat.one_mul] using
    hom_mul (hom_mul (hom_mul (hom_mul (hom_mul (hom_mul
      (hom_pow hz w.z) (hom_pow hh w.h)) (hom_pow hp w.p)) (hom_pow hq w.q))
      (hom_pow he w.e)) (hom_pow hg w.g)) (hom_pow hf w.f)

/-- There are only finitely many standard words in each bidegree. -/
theorem standard_finite (k : ℕ) (hk : 0 < k) (i j : ℕ) :
    Finite {w : StandardWord // standardDeg k w = (i,j)} := by
  let T := {w : StandardWord // standardDeg k w = (i,j)}
  have hb (w : T) :
      w.val.z < j+1 ∧ w.val.h < i+1 ∧ w.val.p < j+1 ∧ w.val.q < j+1 ∧
      w.val.e < j+1 ∧ w.val.g < i+1 ∧ w.val.f < i+1 := by
    have he := w.property
    simp only [standardDeg,Prod.mk.injEq] at he
    have hh := Nat.le_mul_of_pos_left w.val.h (show 0 < 2*k+2 by omega)
    have hf := Nat.le_mul_of_pos_left w.val.f (show 0 < 2*k by omega)
    omega
  let code : T → Fin (j+1) × Fin (i+1) × Fin (j+1) × Fin (j+1) × Fin (j+1) ×
      Fin (i+1) × Fin (i+1) := fun w =>
    (⟨w.val.z,(hb w).1⟩, ⟨w.val.h,(hb w).2.1⟩, ⟨w.val.p,(hb w).2.2.1⟩,
     ⟨w.val.q,(hb w).2.2.2.1⟩, ⟨w.val.e,(hb w).2.2.2.2.1⟩,
     ⟨w.val.g,(hb w).2.2.2.2.2.1⟩, ⟨w.val.f,(hb w).2.2.2.2.2.2⟩)
  apply Finite.of_injective code
  intro x y he
  simp only [code, Prod.mk.injEq, Fin.mk.injEq] at he
  obtain ⟨hz,hh,hp,hq,he,hg,hf⟩ := he
  exact Subtype.ext (StandardWord.ext hz hh hp hq he hg hf)

/-- The degree-specific words span the intersection with the homogeneous piece. -/
theorem standard_slice_span (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (i j : ℕ) :
    (symbolAlgebra ζ).toSubmodule ⊓ homogeneous i j =
    Submodule.span ℂ (Set.range (fun w : {w : StandardWord // standardDeg k w = (i,j)} =>
      standardValue k w.val)) := by
  let D := {w : Quad | quadDeg w = (i,j)}
  let S := Submodule.span ℂ (Set.range
    (fun w : {w : StandardWord // standardDeg k w = (i,j)} => standardValue k w.val))
  let T := Submodule.span ℂ (quadMon '' Dᶜ)
  have hD : homogeneous i j = Submodule.span ℂ (quadMon '' D) := by
    unfold homogeneous
    congr 1
    ext x
    exact ⟨fun ⟨w,hw,he⟩ => ⟨w,hw,he.symm⟩, fun ⟨w,hw,he⟩ => ⟨w,hw,he.symm⟩⟩
  have hs : S ≤ homogeneous i j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,hw⟩,rfl⟩
    have hm := standard_homogeneous k w
    rw [hw] at hm
    exact hm
  have ht : Disjoint T (homogeneous i j) := by
    rw [hD]
    exact quadMon_linearIndependent.disjoint_span_image disjoint_compl_left
  rw [symbolAlgebra_eq_generated k hk ζ hζ, ← standard_span k hk]
  apply le_antisymm
  · have hu : Submodule.span ℂ (Set.range (standardValue k)) ≤ S ⊔ T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      by_cases h : standardDeg k w = (i,j)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨w,h⟩,rfl⟩)
      · have hl : homogeneous (standardDeg k w).1 (standardDeg k w).2 ≤ T := by
          apply Submodule.span_le.mpr
          rintro _ ⟨b,hb,rfl⟩
          refine Submodule.subset_span ⟨b,?_,rfl⟩
          change quadDeg b ≠ (i,j)
          rw [hb,Prod.mk.eta]
          exact h
        exact Submodule.mem_sup_right (hl (standard_homogeneous k w))
    refine (inf_le_inf_right (homogeneous i j) hu).trans ?_
    rw [sup_inf_assoc_of_le T hs, ht.eq_bot, sup_bot_eq]
  · refine le_inf ?_ hs
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact Submodule.subset_span ⟨w.val,rfl⟩

/-- Exact dimension of the algebra generated by order-zero and order-one
invariants inside the full bihomogeneous polynomial space. -/
theorem standard_slice (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (i j : ℕ) :
    Module.finrank ℂ ↥((symbolAlgebra ζ).toSubmodule ⊓ homogeneous i j) =
    Nat.card {w : StandardWord // standardDeg k w = (i,j)} := by
  let T := {w : StandardWord // standardDeg k w = (i,j)}
  have : Finite T := standard_finite k hk i j
  let _ : Fintype T := Fintype.ofFinite T
  have h := (standard_independent k hk).comp (fun w : T => w.val) Subtype.val_injective
  rw [standard_slice_span k hk ζ hζ, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card h

end Nakai.Dic
