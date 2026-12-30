module

public import LocalFiber

/-!
# The invariant subspace after reduction by the point ideal

The coinvariant classes are formed before taking fixed points. Any product of
fixed degree-one classes can be computed using arbitrary representatives.
Averaging those representatives does not affect the product class. Combining
this comparison with restriction to a stabilizer gives the fiber dimension
identity in the coinvariant model of §4.1.
-/

@[expose] public section
noncomputable section
namespace Nakai.LocalAction

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {U : Pieces F A} {G : Type*} [Group G] (L : LocalAction U G)

/-- Degreewise quotient by all multiples of the invariant coefficients
vanishing at the point, without any fixed-point condition on the symbols. -/
abbrev rawPiece (j : ℕ) := U.part j ⧸ U.multipleSpace L.coeff j

abbrev reducePiece (j : ℕ) : U.part j →ₗ[F] L.rawPiece j :=
  (U.multipleSpace L.coeff j).mkQ

theorem mem_extended {j : ℕ} (x : U.part j) :
    x ∈ U.multipleSpace L.coeff j ↔ x.val ∈ L.multiples j := by
  let W := U.multipleSpace L.coeff j
  constructor
  · intro hx
    suffices W ≤ (L.multiples j).comap (U.part j).subtype from this hx
    apply Submodule.span_le.mpr
    rintro a ⟨s,hs,y,hy⟩
    change a.val ∈ L.multiples j
    rw [← hy]
    exact L.scalar_mul hs y.property
  · intro hx
    have hle : L.multiples j ≤ W.map (U.part j).subtype := by
      apply Submodule.span_le.mpr
      rintro a ⟨s,hs,y,hy,rfl⟩
      have ht : s*y ∈ U.part j := by simpa only [zero_add] using U.mul_mem hs.1.1 hy
      exact ⟨⟨s*y,ht⟩,Submodule.subset_span ⟨s,hs,⟨y,hy⟩,rfl⟩,rfl⟩
    obtain ⟨w,hw,he⟩ := hle hx
    exact (show w = x from Subtype.ext he) ▸ hw

theorem same_class {j : ℕ} (x y : U.part j) :
    L.reducePiece j x = L.reducePiece j y ↔ x.val - y.val ∈ L.multiples j := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, reducePiece, Submodule.ker_mkQ,
    L.mem_extended]
  rfl

def actPiece (j : ℕ) (g : G) : U.part j →ₗ[F] U.part j :=
  (L.ρ g).toLinearMap.restrict (L.stable g j)

/-- Action on classes, well-defined by stability of the extended ideal. -/
def actClass (j : ℕ) (g : G) : L.rawPiece j →ₗ[F] L.rawPiece j :=
  (U.multipleSpace L.coeff j).mapQ (U.multipleSpace L.coeff j) (L.actPiece j g)
    (fun x hx => (L.mem_extended _).mpr (L.act_mem ((L.mem_extended x).mp hx) g))

def fixedClasses (j : ℕ) : Submodule F (L.rawPiece j) where
  carrier := {x | ∀ g, L.actClass j g x = x}
  zero_mem' := fun g => map_zero _
  add_mem' := fun ha hb g => by rw [map_add, ha g, hb g]
  smul_mem' := fun _ _ ha g => by rw [map_smul, ha g]

def forget (j : ℕ) : L.fixed.part j →ₗ[F] U.part j :=
  Submodule.inclusion (fun _ hx => hx.1)

/-- The canonical reduction of invariant representatives to invariant classes. -/
def onFixed (j : ℕ) : L.fixed.part j →ₗ[F] L.fixedClasses j :=
  ((L.reducePiece j).comp (L.forget j)).codRestrict (L.fixedClasses j) fun x g => by
    change L.reducePiece j (L.actPiece j g (L.forget j x)) = L.reducePiece j (L.forget j x)
    exact congrArg _ (Subtype.ext (x.property.2 g))

variable [Fintype G] [CharZero F]

theorem kernel_onFixed (j : ℕ) :
    (L.onFixed j).ker = L.fixed.multipleSpace L.coeff j := by
  ext x
  rw [LinearMap.mem_ker, L.fixed_ideal, Subtype.ext_iff]
  change L.reducePiece j (L.forget j x) = 0 ↔ _
  rw [← LinearMap.mem_ker, reducePiece, Submodule.ker_mkQ, L.mem_extended]
  rfl

/-- Averaging produces an invariant lift of any invariant class. -/
theorem surjective_onFixed (j : ℕ) : Function.Surjective (L.onFixed j) := by
  intro y
  obtain ⟨x,hx⟩ := (U.multipleSpace L.coeff j).mkQ_surjective y.val
  refine ⟨U.reynolds L.ρ L.stable j x, Subtype.ext ?_⟩
  have he : L.forget j (U.reynolds L.ρ L.stable j x) =
      (Fintype.card G : F)⁻¹ • ∑ g, L.actPiece j g x := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, Submodule.coe_sum]
    rfl
  have hf (g : G) : L.reducePiece j (L.actPiece j g x) = y.val := by
    change L.actClass j g ((U.multipleSpace L.coeff j).mkQ x) = _
    rw [hx]
    exact y.property g
  change L.reducePiece j (L.forget j (U.reynolds L.ρ L.stable j x)) = _
  rw [he, map_smul, map_sum]
  simp only [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _


/-- Reduce the product of arbitrary degree-one representatives. -/
def productClass (j : ℕ) (l : List (U.part 1)) (h : l.length = j) : L.rawPiece j :=
  L.reducePiece j ⟨(l.map Subtype.val).prod, by rw [← h]; exact U.word_mem l⟩

omit [Fintype G] [CharZero F] in
private theorem congruent_words (l w : List (U.part 1))
    (he : l.map (L.reducePiece 1) = w.map (L.reducePiece 1)) :
    (l.map Subtype.val).prod - (w.map Subtype.val).prod ∈ L.multiples l.length := by
  induction l generalizing w with
  | nil =>
    cases w
    · simp
    · simp at he
  | cons a l ih =>
    cases w with
    | nil => simp at he
    | cons b w =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at he
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons]
      have h₁ := L.mul_right (ih w he.2) b.property
      have h₂ := L.mul_right ((L.same_class a b).mp he.1) (U.word_mem l)
      rw [Nat.add_comm 1] at h₂
      convert Submodule.add_mem _ h₁ h₂ using 1
      ring

omit [Fintype G] [CharZero F] in
/-- A word depends only on its sequence of classes. -/
theorem productClass_eq {j : ℕ} {l w : List (U.part 1)} (hl : l.length = j) (hw : w.length = j)
    (he : l.map (L.reducePiece 1) = w.map (L.reducePiece 1)) :
    L.productClass j l hl = L.productClass j w hw := by
  unfold productClass
  rw [L.same_class]
  have hh := L.congruent_words l w he
  rw [hl] at hh
  exact hh

private theorem lift_list (l : List (U.part 1))
    (hf : ∀ x ∈ l, L.reducePiece 1 x ∈ L.fixedClasses 1) :
    ∃ w : List (L.fixed.part 1),
      (w.map (L.forget 1)).map (L.reducePiece 1) = l.map (L.reducePiece 1) := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨y,hy⟩ := L.surjective_onFixed 1 ⟨_,hf x List.mem_cons_self⟩
    obtain ⟨w,hw⟩ := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    refine ⟨y::w, ?_⟩
    rw [List.map_cons, List.map_cons, List.map_cons, hw, List.cons.injEq]
    exact ⟨congrArg Subtype.val hy, rfl⟩

/-- The product of fixed classes has a representative which is already a
word of fixed symbols, even when the supplied factors are not fixed. -/
theorem lift_class_product (j : ℕ) (l : List (U.part 1)) (hl : l.length = j)
    (hf : ∀ x ∈ l, L.reducePiece 1 x ∈ L.fixedClasses 1) :
    ∃ z ∈ L.fixed.products j, (L.onFixed j z).val = L.productClass j l hl := by
  obtain ⟨w,hw⟩ := L.lift_list l hf
  have hlen : (w.map (L.forget 1)).length = j := by
    rw [← List.length_map (f := L.reducePiece 1), hw, List.length_map, hl]
  have hlen' : w.length = j := (List.length_map (f := L.forget 1)).symm.trans hlen
  refine ⟨⟨_, show (w.map Subtype.val).prod ∈ L.fixed.part j by
    rw [← hlen']; exact L.fixed.word_mem w⟩, ⟨w,hlen',rfl⟩,?_⟩
  rw [← L.productClass_eq hlen hl hw]
  unfold productClass
  apply congrArg (L.reducePiece j)
  apply Subtype.ext
  change (w.map Subtype.val).prod = ((w.map (L.forget 1)).map Subtype.val).prod
  rw [List.map_map]
  rfl

theorem productClass_fixed (j : ℕ) (l : List (U.part 1)) (hl : l.length = j)
    (hf : ∀ x ∈ l, L.reducePiece 1 x ∈ L.fixedClasses 1) :
    L.productClass j l hl ∈ L.fixedClasses j := by
  obtain ⟨z,_,hz⟩ := L.lift_class_product j l hl hf
  rw [← hz]
  exact (L.onFixed j z).property

/-- Product subspace in the fixed part of the actual coinvariant classes.
Each factor is required to be fixed only modulo the extended ideal. -/
def classProducts (j : ℕ) : Submodule F (L.fixedClasses j) :=
  Submodule.span F {v | ∃ (l : List (U.part 1)) (hl : l.length = j),
    (∀ x ∈ l, L.reducePiece 1 x ∈ L.fixedClasses 1) ∧ L.productClass j l hl = v.val}


theorem image_classProducts (j : ℕ) :
    (L.fixed.productSpace j).map (L.onFixed j) = L.classProducts j := by
  rw [Pieces.productSpace, Submodule.map_span, classProducts]
  congr 1
  ext v
  constructor
  · rintro ⟨z,⟨w,hw,he⟩,rfl⟩
    refine ⟨w.map (L.forget 1), by rw [List.length_map,hw],?_,?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact (L.onFixed 1 y).property
    · unfold productClass
      apply congrArg (L.reducePiece j)
      apply Subtype.ext
      change ((w.map (L.forget 1)).map Subtype.val).prod = z.val
      rw [List.map_map]
      exact he
  · rintro ⟨l,hl,hf,hv⟩
    obtain ⟨z,hz,he⟩ := L.lift_class_product j l hl hf
    exact ⟨z,hz,Subtype.ext (he.trans hv)⟩

abbrev classDefect (j : ℕ) := L.fixedClasses j ⧸ L.classProducts j

/-- Quotienting the invariant symbols by the scalar and product spaces gives
the quotient of invariant coinvariant classes by products of such classes. -/
def invariantClassEquiv (j : ℕ) :
    L.fixed.reducedDefect L.coeff j ≃ₗ[F] L.classDefect j := by
  let t := (L.classProducts j).mkQ.comp (L.onFixed j)
  have ht : Function.Surjective t :=
    (L.classProducts j).mkQ_surjective.comp (L.surjective_onFixed j)
  refine (Submodule.quotientQuotientEquivQuotientSup _ _).trans
    ((Submodule.quotEquivOfEq _ _ ?_).trans (t.quotKerEquivOfSurjective ht))
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← L.image_classProducts j,
    Submodule.comap_map_eq, L.kernel_onFixed]

/-- The local fiber equivalence of §4.1 for the symbol quotient in every
degree. Reduction uses the stabilizer's own ideal at the point. -/
def coinvariant_fiber (j : ℕ) :
    L.fixed.reducedDefect L.coeff j ≃ₗ[F] L.atPoint.classDefect j := by
  classical
  exact (L.stabilizer_fiber j).trans (L.atPoint.invariantClassEquiv j)

/-- The dimension of the symbol fiber at the point is the invariant
coinvariant dimension less the rank of products of invariant linear classes. -/
theorem coinvariant_fiber_dim (j : ℕ) [FiniteDimensional F (L.atPoint.fixedClasses j)] :
    Module.finrank F (L.fixed.reducedDefect L.coeff j) =
      Module.finrank F (L.atPoint.fixedClasses j) -
      Module.finrank F (L.atPoint.classProducts j) :=
  (L.coinvariant_fiber j).finrank_eq.trans (Submodule.finrank_quotient _)

end Nakai.LocalAction
end
