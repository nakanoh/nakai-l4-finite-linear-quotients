module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Algebra.Hom

/-!
# Product ranks and reduction to invariant fibers

Only the unit and multiplication laws of the homogeneous pieces are required.
The resulting theorems apply to coefficient reductions compatible with a
finite group action. They do not construct the orbit interpolation map.
-/

@[expose] public section
namespace Nakai
noncomputable section

variable (F A : Type*) [Field F] [CommRing A] [Algebra F A]

/-- A multiplicative family of homogeneous subspaces. -/
structure Pieces where
  part : ℕ → Submodule F A
  unit_mem : (1 : A) ∈ part 0
  mul_mem : ∀ {i j : ℕ} {x y : A}, x ∈ part i → y ∈ part j → x*y ∈ part (i+j)

namespace Pieces
variable {F A} (U : Pieces F A)

/-- Products are calculated in the ambient algebra, including the empty word. -/
def products (j : ℕ) : Set (U.part j) :=
  {x | ∃ l : List (U.part 1), l.length = j ∧ (l.map Subtype.val).prod = x.val}

theorem word_mem (l : List (U.part 1)) :
    (l.map Subtype.val).prod ∈ U.part l.length := by
  induction l with
  | nil => exact U.unit_mem
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    exact U.mul_mem a.property ih

def productSpace (j : ℕ) : Submodule F (U.part j) := Submodule.span F (U.products j)

abbrev defect (j : ℕ) := (U.part j) ⧸ U.productSpace j

/-- The difference of the two dimensions defining b in §1. -/
def b (j : ℕ) : ℕ := Module.finrank F (U.part j) - Module.finrank F (U.productSpace j)

theorem defect_dim (j : ℕ) [FiniteDimensional F (U.part j)] :
    Module.finrank F (U.defect j) = U.b j :=
  Submodule.finrank_quotient (U.productSpace j)

theorem positive_iff (j : ℕ) [FiniteDimensional F (U.part j)] :
    0 < U.b j ↔ U.productSpace j ≠ ⊤ := by
  constructor
  · intro h ht
    rw [b, Submodule.eq_top_iff_finrank_eq.mp ht, Nat.sub_self] at h
    exact Nat.lt_irrefl _ h
  · exact fun h => Nat.sub_pos_of_lt (Submodule.finrank_lt h)

theorem positive_iff_nontrivial (j : ℕ) [FiniteDimensional F (U.part j)] :
    0 < U.b j ↔ Nontrivial (U.defect j) := by
  rw [← defect_dim, Module.finrank_pos_iff]

theorem first_generated : U.productSpace 1 = ⊤ := by
  refine top_unique (fun x _ => Submodule.subset_span ?_)
  exact ⟨[x], rfl, by simp⟩

theorem first_b : U.b 1 = 0 := by
  rw [b, first_generated, finrank_top, Nat.sub_self]

variable {B : Type*} [CommRing B] [Algebra F B] (V : Pieces F B)
    (f : A →ₐ[F] B) (hf : ∀ i x, x ∈ U.part i → f x ∈ V.part i)

/-- Restriction of the coefficient reduction to a homogeneous piece. -/
def reduce (j : ℕ) : U.part j →ₗ[F] V.part j :=
  f.toLinearMap.restrict (hf j)

theorem image_products (j : ℕ) (h₁ : Function.Surjective (U.reduce V f hf 1)) :
    U.reduce V f hf j '' U.products j = V.products j := by
  have natural (l : List (U.part 1)) :
      f (l.map Subtype.val).prod =
      ((l.map (U.reduce V f hf 1)).map Subtype.val).prod := by
    induction l with
    | nil => exact map_one f
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]
      rfl
  have lift (l : List (V.part 1)) : ∃ w, List.map (U.reduce V f hf 1) w = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons b l ih =>
      obtain ⟨a,rfl⟩ := h₁ b
      obtain ⟨w,rfl⟩ := ih
      exact ⟨a::w,rfl⟩
  ext y
  constructor
  · rintro ⟨x,⟨l,hl,he⟩,rfl⟩
    refine ⟨l.map (U.reduce V f hf 1), (List.length_map _).trans hl, ?_⟩
    rw [← natural, he]
    rfl
  · rintro ⟨l, hl, he⟩
    obtain ⟨w,hw⟩ := lift l
    have len : w.length = j := by rw [← List.length_map (f := U.reduce V f hf 1), hw, hl]
    refine ⟨⟨_, show (w.map Subtype.val).prod ∈ U.part j by rw [← len]; exact U.word_mem w⟩,
      ⟨w, len, rfl⟩, Subtype.ext ?_⟩
    change f (w.map Subtype.val).prod = y.val
    rw [natural, hw, he]

theorem image_productSpace (j : ℕ) (h₁ : Function.Surjective (U.reduce V f hf 1)) :
    (U.productSpace j).map (U.reduce V f hf j) = V.productSpace j := by
  rw [productSpace, Submodule.map_span, U.image_products V f hf j h₁]
  rfl

/-- Reduction of the intrinsic defect by the image of the reduction kernel. -/
abbrev fiber (j : ℕ) :=
  U.defect j ⧸ (U.reduce V f hf j).ker.map (U.productSpace j).mkQ

def fiberEquiv (j : ℕ) (h₁ : Function.Surjective (U.reduce V f hf 1))
    (hj : Function.Surjective (U.reduce V f hf j)) :
    U.fiber V f hf j ≃ₗ[F] V.defect j := by
  let t := (V.productSpace j).mkQ.comp (U.reduce V f hf j)
  have ht : Function.Surjective t := (V.productSpace j).mkQ_surjective.comp hj
  refine (Submodule.quotientQuotientEquivQuotientSup _ _).trans
    ((Submodule.quotEquivOfEq _ _ ?_).trans (t.quotKerEquivOfSurjective ht))
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← U.image_productSpace V f hf j h₁,
    Submodule.comap_map_eq]

theorem fiber_dim (j : ℕ) [FiniteDimensional F (V.part j)]
    (h₁ : Function.Surjective (U.reduce V f hf 1)) (hj : Function.Surjective (U.reduce V f hf j)) :
    Module.finrank F (U.fiber V f hf j) = V.b j :=
  (U.fiberEquiv V f hf j h₁ hj).finrank_eq.trans (V.defect_dim j)

variable {G : Type*} [Group G] (ρ : G →* (A →ₐ[F] A)) (σ : G →* (B →ₐ[F] B))

/-- Take the fixed subspace in each degree. -/
def fixed : Pieces F A where
  part i :=
    { carrier := {a | a ∈ U.part i ∧ ∀ g, ρ g a = a}
      zero_mem' := ⟨Submodule.zero_mem _, fun g => map_zero (ρ g)⟩
      add_mem' := by
        rintro a b ⟨ha, h⟩ ⟨hb, h'⟩
        exact ⟨Submodule.add_mem _ ha hb, fun g => by rw [map_add, h g, h' g]⟩
      smul_mem' := by
        rintro c a ⟨ha,h⟩
        exact ⟨Submodule.smul_mem _ c ha, fun g => by rw [map_smul, h g]⟩ }
  unit_mem := ⟨U.unit_mem, fun g => map_one (ρ g)⟩
  mul_mem := by
    rintro _ _ a b ⟨ha,h⟩ ⟨hb,h'⟩
    exact ⟨U.mul_mem ha hb, fun g => by rw [map_mul, h g, h' g]⟩

variable (heq : ∀ g x, f (ρ g x) = σ g (f x))

include hf heq in
theorem maps_fixed (i : ℕ) (x : A) (hx : x ∈ (U.fixed ρ).part i) :
    f x ∈ (V.fixed σ).part i :=
  ⟨hf i x hx.1, fun g => by rw [← heq, hx.2 g]⟩

variable [Fintype G] (stable : ∀ g i x, x ∈ U.part i → ρ g x ∈ U.part i)

def reynolds (i : ℕ) : U.part i →ₗ[F] (U.fixed ρ).part i where
  toFun x := ⟨(Fintype.card G : F)⁻¹ • ∑ g, ρ g x.val, by
    refine ⟨(U.part i).smul_mem _ ((U.part i).sum_mem fun g _ => stable g i x.val x.property), ?_⟩
    intro h
    rw [map_smul, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => by
      change ρ h (ρ g x.val) = ρ (h*g) x.val
      rw [map_mul, AlgHom.mul_apply])⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul, ← Finset.smul_sum]
    rw [smul_comm]

variable [CharZero F]

include heq stable in
theorem fixed_surjective (i : ℕ) (h : Function.Surjective (U.reduce V f hf i)) :
    Function.Surjective ((U.fixed ρ).reduce (V.fixed σ) f (U.maps_fixed V f hf ρ σ heq) i) := by
  intro y
  obtain ⟨x,hx⟩ := h ⟨y.val,y.property.1⟩
  have hxy : f x.val = y.val := congrArg Subtype.val hx
  refine ⟨U.reynolds ρ stable i x, Subtype.ext ?_⟩
  change f ((Fintype.card G : F)⁻¹ • ∑ g, ρ g x.val) = y.val
  rw [map_smul, map_sum]
  have he : ∀ g, f (ρ g x.val) = y.val := fun g => by rw [heq, hxy, y.property.2]
  simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

/-- Degree j of the module generated by multiplication by elements of S. -/
def multipleSpace (S : Set A) (j : ℕ) : Submodule F (U.part j) :=
  Submodule.span F {x | ∃ s ∈ S, ∃ y : U.part j, s * y.val = x.val}

variable (S : Set A) (hs : ∀ s ∈ S, ∀ g, ρ g s = s)

include hs in
omit [CharZero F] in
theorem reynolds_multiple (j : ℕ) (x : U.part j) (hx : x ∈ U.multipleSpace S j) :
    U.reynolds ρ stable j x ∈ (U.fixed ρ).multipleSpace S j := by
  unfold multipleSpace at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hS, y, hy⟩ := hx
    apply Submodule.subset_span
    refine ⟨s, hS, U.reynolds ρ stable j y, ?_⟩
    change s * ((Fintype.card G : F)⁻¹ • ∑ g, ρ g y.val) =
      (Fintype.card G : F)⁻¹ • ∑ g, ρ g x.val
    rw [← hy, mul_smul_comm, Finset.mul_sum]
    simp only [map_mul, hs s hS]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

include hs stable in
theorem fixed_kernel (j : ℕ) (hk : (U.reduce V f hf j).ker = U.multipleSpace S j) :
    ((U.fixed ρ).reduce (V.fixed σ) f (U.maps_fixed V f hf ρ σ heq) j).ker =
      (U.fixed ρ).multipleSpace S j := by
  ext x
  constructor
  · intro h
    let a : U.part j := ⟨x.val,x.property.1⟩
    have ha : a ∈ U.multipleSpace S j := by
      rw [← hk, LinearMap.mem_ker]
      have he := congrArg Subtype.val (LinearMap.mem_ker.mp h)
      exact Subtype.ext he
    have he : U.reynolds ρ stable j a = x := by
      apply Subtype.ext
      change (Fintype.card G : F)⁻¹ • ∑ g, ρ g x.val = x.val
      simp only [x.property.2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F]
      exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _
    rw [← he]
    exact U.reynolds_multiple ρ stable S hs j a ha
  · intro h
    suffices hh : (U.fixed ρ).multipleSpace S j ≤
        ((U.fixed ρ).reduce (V.fixed σ) f (U.maps_fixed V f hf ρ σ heq) j).ker from hh h
    apply Submodule.span_le.mpr
    rintro b ⟨s, hS, y, hy⟩
    have hb : (⟨b.val,b.property.1⟩ : U.part j) ∈ (U.reduce V f hf j).ker := by
      rw [hk]
      exact Submodule.subset_span ⟨s,hS,⟨y.val,y.property.1⟩,hy⟩
    have he := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
    exact LinearMap.mem_ker.mpr (Subtype.ext he)

/-- Quotient of the defect by the image of coefficient multiples. -/
abbrev reducedDefect (j : ℕ) :=
  U.defect j ⧸ (U.multipleSpace S j).map (U.productSpace j).mkQ

include hs stable heq in
/-- If an equivariant graded reduction is onto in degrees one and j, and
the kernel upstairs is generated by fixed coefficients, then the dimension
of the reduced obstruction is exactly the product rank defect downstairs. -/
theorem fixed_fiber_dim (j : ℕ) [FiniteDimensional F ((V.fixed σ).part j)]
    (h₁ : Function.Surjective (U.reduce V f hf 1))
    (hj : Function.Surjective (U.reduce V f hf j))
    (hk : (U.reduce V f hf j).ker = U.multipleSpace S j) :
    Module.finrank F ((U.fixed ρ).reducedDefect S j) = (V.fixed σ).b j := by
  unfold reducedDefect
  rw [← U.fixed_kernel V f hf ρ σ heq stable S hs j hk]
  exact (U.fixed ρ).fiber_dim (V.fixed σ) f (U.maps_fixed V f hf ρ σ heq) j
    (U.fixed_surjective V f hf ρ σ heq stable 1 h₁)
    (U.fixed_surjective V f hf ρ σ heq stable j hj)

end Pieces
end
end Nakai
