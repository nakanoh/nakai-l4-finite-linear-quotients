module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Stabilizers and removal of reflections

For the residual action we work with a quotient by a normal subgroup and
an orbit-separating equivariant map. To exclude residual reflections we
use polynomial restrictions to affine lines and a two-plane argument.
The quotient map need not be linear.
-/

@[expose] public section
namespace Nakai.Action
open Module Polynomial
noncomputable section

variable {K G V W : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ρ : Representation K G V)

def fixedSpace (g : G) : Submodule K V := LinearMap.ker (1 - ρ g)

theorem mem_fixed {g : G} {x : V} : x ∈ fixedSpace ρ g ↔ ρ g x = x := by
  rw [fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, eq_comm]
  rfl

def commonFixed (L : Subgroup G) : Submodule K V :=
  ⨅ g : L, fixedSpace ρ g.val

theorem mem_common {L : Subgroup G} {x : V} :
    x ∈ commonFixed ρ L ↔ ∀ g ∈ L, ρ g x = x := by
  simp only [commonFixed, Submodule.mem_iInf, mem_fixed, Subtype.forall]

def stabilizer (x : V) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by change ρ 1 x = x; rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb
    change ρ (a*b) x = x
    rw [map_mul, mul_apply_eq_comp, show ρ b x = x from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change ρ a⁻¹ x = x
    exact (ρ.inv_apply_eq_iff).mpr (show ρ a x = x from ha).symm

def pointwise (U : Submodule K V) : Subgroup G := ⨅ x : U, stabilizer ρ x.val

theorem mem_pointwise {U : Submodule K V} {g : G} :
    g ∈ pointwise ρ U ↔ U ≤ fixedSpace ρ g := by
  rw [pointwise, Subgroup.mem_iInf]
  exact ⟨fun h x hx => (mem_fixed ρ).mpr (h ⟨x,hx⟩),
    fun h x => (mem_fixed ρ).mp (h x.property)⟩

/-- A single point of any subspace realizes its pointwise stabilizer. -/
theorem realize_pointwise [Finite G] [Infinite K] (U : Submodule K V) :
    ∃ x ∈ U, stabilizer ρ x = pointwise ρ U := by
  let I := {g : G // g ∉ pointwise ρ U}
  let p : I → Submodule K U := fun g => (fixedSpace ρ g.val).comap U.subtype
  have hp (g : I) : p g ≠ ⊤ :=
    fun e => g.property ((mem_pointwise ρ).mpr (Submodule.comap_subtype_eq_top.mp e))
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.val,x.property, ?_⟩
  ext g
  constructor
  · intro h
    by_contra hn
    exact hx ⟨g,hn⟩ ((mem_fixed ρ).mpr h)
  · intro h
    exact (mem_fixed ρ).mp ((mem_pointwise ρ).mp h x.property)

/-- The exact subgroup test of §4.2. -/
theorem realized_iff [Finite G] [Infinite K] (L : Subgroup G) :
    (∃ x : V, stabilizer ρ x = L) ↔ pointwise ρ (commonFixed ρ L) = L := by
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x ∈ commonFixed ρ (stabilizer ρ x) := (mem_common ρ).mpr (fun _ h => h)
    ext g
    rw [mem_pointwise]
    exact ⟨fun h => (mem_fixed ρ).mp (h hx),
      fun h _ hy => (mem_fixed ρ).mpr ((mem_common ρ).mp hy g h)⟩
  · intro h
    obtain ⟨x,_,hx⟩ := realize_pointwise ρ (commonFixed ρ L)
    exact ⟨x,hx.trans h⟩

variable (N : Subgroup G) [N.Normal] (σ : Representation K (G ⧸ N) W)
    (π : V → W) (equiv : ∀ g x, π (ρ g x) = σ (QuotientGroup.mk' N g) (π x))
    (sep : ∀ x y, π x = π y → ∃ n ∈ N, ρ n x = y)

include equiv sep in
theorem fixed_lift_iff (h : G ⧸ N) (x : V) :
    π x ∈ fixedSpace σ h ↔
      ∃ g : G, QuotientGroup.mk' N g = h ∧ x ∈ fixedSpace ρ g := by
  rw [mem_fixed]
  constructor
  · intro hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N h
    obtain ⟨n, hn, he⟩ := sep (ρ g x) x ((equiv g x).trans hx)
    refine ⟨n*g, ?_, (mem_fixed ρ).mpr ?_⟩
    · rw [map_mul, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).mpr hn,
        one_mul]
    · rw [map_mul, mul_apply_eq_comp, he]
  · rintro ⟨g,rfl,hx⟩
    rw [← equiv, (mem_fixed ρ).mp hx]

include equiv sep in
/-- Fixed points in the quotient are the union of the images of the
fixed spaces of the elements of a coset. -/
theorem fixed_union (onto : Function.Surjective π) (h : G ⧸ N) :
    (fixedSpace σ h : Set W) = ⋃ g : {g : G // QuotientGroup.mk' N g = h},
      π '' (fixedSpace ρ g.val : Set V) := by
  ext y
  obtain ⟨x,rfl⟩ := onto y
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨g,hg,hx⟩ := (fixed_lift_iff ρ N σ π equiv sep h x).mp hx
    exact ⟨⟨g,hg⟩,x,hx,rfl⟩
  · rintro ⟨g,v,hv,e⟩
    rw [← e]
    exact (fixed_lift_iff ρ N σ π equiv sep h v).mpr ⟨g.val,g.property,hv⟩

theorem fixed_proper (faithful : Function.Injective ρ) {g : G} (hg : g ≠ 1) :
    fixedSpace ρ g ≠ ⊤ := by
  intro he
  apply hg
  apply faithful
  rw [map_one]
  exact (sub_eq_zero.mp (LinearMap.ker_eq_top.mp he)).symm

include equiv sep in
/-- Faithfulness follows already from orbit separation and equivariance. -/
theorem residual_faithful [Finite G] [Infinite K] (faithful : Function.Injective ρ) :
    Function.Injective σ := by
  have key (h : G ⧸ N) (he : σ h = 1) : h = 1 := by
    by_contra hn
    let I := {g : G // QuotientGroup.mk' N g = h}
    have hp (g : I) : fixedSpace ρ g.val ≠ ⊤ := by
      apply fixed_proper ρ faithful
      intro e
      exact hn (g.property.symm.trans (by rw [e, map_one]))
    obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hp
    have hh : π x ∈ fixedSpace σ h := (mem_fixed σ).mpr (by rw [he]; rfl)
    obtain ⟨g,hg,hfix⟩ := (fixed_lift_iff ρ N σ π equiv sep h x).mp hh
    exact hx ⟨g,hg⟩ hfix
  intro a b he
  have h : b⁻¹*a = 1 := key _ ((MonoidHom.eq_iff σ).mp he)
  exact (inv_mul_eq_one.mp h).symm

/-- The restriction of a function to every affine line is a polynomial. -/
def PolynomialOnLines (f : V → K) : Prop :=
  ∀ u v : V, ∃ p : K[X], ∀ t : K, p.eval t = f (u + t • v)

variable [IsAlgClosed K]

theorem constant_on_avoiding_line {f : V → K} (hp : PolynomialOnLines f)
    (u v : V) (hn : ∀ t : K, f (u + t • v) ≠ 0) (s : K) :
    f (u + s • v) = f u := by
  obtain ⟨p,hp⟩ := hp u v
  have hd : p.degree = 0 := by
    by_contra h
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p h
    exact hn x ((hp x).symm.trans hx)
  have eq : p.eval s = p.eval 0 := by rw [eq_C_of_degree_le_zero hd.le]; simp
  rw [hp, hp, zero_smul, add_zero] at eq
  exact eq

/-- A nonempty hypersurface cannot be covered by finitely many subspaces
of codimension at least two. The affine-line polynomial hypothesis suffices. -/
theorem avoids_small_cover [Infinite K] [FiniteDimensional K V] {I : Type*} [Finite I]
    {f : V → K} (hp : PolynomialOnLines f) (h0 : f 0 = 0)
    (U : I → Submodule K V) (hs : ∀ i, finrank K (U i) + 1 < finrank K V) :
    ∃ v : V, f v = 0 ∧ ∀ i, v ∉ U i := by
  have hproper (i : I) : U i ≠ ⊤ := by
    intro he
    have hi := hs i
    rw [he, finrank_top] at hi
    omega
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hproper
  by_contra! cover
  have hx0 : x ≠ 0 := by
    intro e
    obtain ⟨i,hi⟩ := cover x (e ▸ h0)
    exact hx i hi
  let L := Submodule.span K {x}
  have hp' (i : I) : U i ⊔ L ≠ ⊤ := by
    intro he
    have hi := (U i).finrank_sup_add_finrank_inf_eq L
    rw [he, finrank_top, show finrank K L = 1 from finrank_span_singleton hx0] at hi
    have := hs i
    omega
  obtain ⟨y,hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => U i ⊔ L) hp'
  have away (t s : K) (hs : s ≠ 0) : f (t • x + s • y) ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := cover _ he
    apply hy i
    apply ((U i ⊔ L).smul_mem_iff hs).mp
    refine Submodule.mem_sup.mpr ⟨_, hi, -(t • x), L.neg_mem
      (L.smul_mem _ (Submodule.mem_span_singleton_self _)), ?_⟩
    rw [add_comm (t • x), add_assoc, add_neg_cancel, add_zero]
  have hy0 : ∀ s : K, f (y+s • x) ≠ 0 := by
    intro s
    simpa only [one_smul, add_comm] using away s 1 one_ne_zero
  have core (t : K) (ht : t ≠ 0) : f (t • x) = f y := by
    have ht0 : ∀ s : K, f (t • x + s • y) ≠ 0 := by
      intro s
      by_cases hs : s = 0
      · rw [hs, zero_smul, add_zero]
        intro e
        obtain ⟨i,hi⟩ := cover _ e
        exact hx i (((U i).smul_mem_iff ht).mp hi)
      exact away t s hs
    rw [← constant_on_avoiding_line hp _ _ ht0 1, one_smul, add_comm]
    exact constant_on_avoiding_line hp _ _ hy0 t
  obtain ⟨p,he⟩ := hp 0 x
  have hc : p = C (f y) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
    intro t ht
    change p.eval t = (C (f y)).eval t
    rw [he, zero_add, core t ht.2, eval_C]
  have hz := he 0
  rw [hc, eval_C, zero_smul, add_zero, h0] at hz
  exact hy0 0 (by rw [zero_smul, add_zero, hz])

/-- Rank of the moved part, using the actual linear endomorphism. -/
def movedRank (g : G) : ℕ := finrank K (LinearMap.range (1 - ρ g))

omit [IsAlgClosed K] in
theorem movedRank_conj (g h : G) : movedRank ρ (h*g*h⁻¹) = movedRank ρ g := by
  let e := LinearEquiv.ofBijective (ρ h) (ρ.apply_bijective h)
  have eq (x : V) : (1 - ρ (h*g*h⁻¹) : Module.End K V) (ρ h x) =
      ρ h ((1 - ρ g : Module.End K V) x) := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, map_mul, mul_apply_eq_comp,
      Representation.inv_self_apply]
  symm
  apply LinearEquiv.finrank_eq
    (e.ofSubmodules (LinearMap.range (1 - ρ g)) (LinearMap.range (1 - ρ (h*g*h⁻¹))) ?_)
  ext v
  constructor
  · rintro ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨ρ h x, eq x⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (ρ.apply_bijective h).2 y
    exact ⟨_,⟨x,rfl⟩,(eq x).symm⟩

/-- The subgroup generated by all elements of moved rank one. -/
def reflections : Subgroup G := Subgroup.closure {g | movedRank ρ g = 1}

omit [IsAlgClosed K] in
instance reflections_normal : (reflections ρ).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  unfold reflections
  apply Subgroup.le_normalizer_closure_iff.mpr
  intro h _ g hg
  apply Subgroup.subset_closure
  change movedRank ρ (h*g*h⁻¹) = 1
  rw [movedRank_conj]
  exact hg

omit [IsAlgClosed K] in
theorem residual_trivial_iff :
    Subsingleton (G ⧸ reflections ρ) ↔ reflections ρ = ⊤ :=
  QuotientGroup.subsingleton_iff

omit [IsAlgClosed K] in
theorem rank_sum [FiniteDimensional K V] (g : G) :
    movedRank ρ g + finrank K (fixedSpace ρ g) = finrank K V :=
  (1 - ρ g : Module.End K V).finrank_range_add_finrank_ker

omit [IsAlgClosed K] in
theorem rank_one_hyperplane [FiniteDimensional K V] (g : G) (hr : movedRank ρ g = 1) :
    ∃ ℓ : Module.Dual K V, ∀ v, ℓ v = 0 ↔ v ∈ fixedSpace ρ g := by
  have hdim := rank_sum ρ g
  rw [hr] at hdim
  obtain ⟨x,hx⟩ : ∃ x, x ∉ fixedSpace ρ g := by
    by_contra! h
    have e : fixedSpace ρ g = ⊤ := top_unique (fun x _ => h x)
    rw [e, finrank_top] at hdim
    omega
  obtain ⟨ℓ, hℓ, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hle : fixedSpace ρ g ≤ ℓ.ker := by
    intro v hv
    have hm := Submodule.mem_map_of_mem (f := ℓ) hv
    rw [he, Submodule.mem_bot] at hm
    exact LinearMap.mem_ker.mpr hm
  have hp : ℓ.ker ≠ ⊤ := by
    intro he
    exact hℓ (LinearMap.mem_ker.mp (he.symm ▸ Submodule.mem_top : x ∈ ℓ.ker))
  have hl := Submodule.finrank_lt hp
  have eq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact ⟨ℓ, fun v => by rw [eq, LinearMap.mem_ker]⟩

include equiv sep in
/-- Every residual reflection has a reflection in its coset. The proof
uses no dimension formula for the images of subspaces. -/
theorem lift_reflection [Finite G] [Infinite K] [FiniteDimensional K V]
    [FiniteDimensional K W] (faithful : Function.Injective ρ)
    (polynomial : ∀ ℓ : Module.Dual K W, PolynomialOnLines (ℓ ∘ π))
    (h : G ⧸ N) (hr : movedRank σ h = 1) :
    ∃ g : G, QuotientGroup.mk' N g = h ∧ movedRank ρ g = 1 := by
  obtain ⟨ℓ,hℓ⟩ := rank_one_hyperplane σ h hr
  have hn : h ≠ 1 := by
    rintro rfl
    rw [movedRank, map_one σ, sub_self, LinearMap.range_zero, finrank_bot] at hr
    contradiction
  have h0 : (ℓ ∘ π) 0 = 0 := by
    apply (hℓ _).mpr
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N h
    exact (fixed_lift_iff ρ N σ π equiv sep _ _).mpr
      ⟨g,rfl,Submodule.zero_mem _⟩
  let I := {g : G // QuotientGroup.mk' N g = h}
  by_contra! hnone
  have hs (g : I) : finrank K (fixedSpace ρ g.val) + 1 < finrank K V := by
    have hne : g.val ≠ 1 := fun e => hn (g.property.symm.trans (by rw [e, map_one]))
    have hl := Submodule.finrank_lt (fixed_proper ρ faithful hne)
    have hh := rank_sum ρ g.val
    have hr' := hnone g.val g.property
    omega
  obtain ⟨x,hx,ha⟩ := avoids_small_cover (polynomial ℓ) h0
    (fun g : I => fixedSpace ρ g.val) hs
  obtain ⟨g,hg,hx'⟩ := (fixed_lift_iff ρ N σ π equiv sep h x).mp ((hℓ _).mp hx)
  exact ha ⟨g,hg⟩ hx'

include equiv sep in
/-- In particular this applies to a normal subgroup generated by all
pseudoreflections. -/
theorem residual_small [Finite G] [Infinite K] [FiniteDimensional K V]
    [FiniteDimensional K W] (faithful : Function.Injective ρ)
    (polynomial : ∀ ℓ : Module.Dual K W, PolynomialOnLines (ℓ ∘ π))
    (contains : ∀ g, movedRank ρ g = 1 → g ∈ N) :
    Function.Injective σ ∧ ∀ h, h ≠ 1 → 2 ≤ movedRank σ h := by
  have hf := residual_faithful ρ N σ π equiv sep faithful
  refine ⟨hf, fun h hn => ?_⟩
  have hl := Submodule.finrank_lt (fixed_proper σ hf hn)
  have hd := rank_sum σ h
  by_contra! hlt
  obtain ⟨g,hg,hr⟩ := lift_reflection ρ N σ π equiv sep faithful polynomial h (by omega)
  exact hn (hg.symm.trans ((QuotientGroup.eq_one_iff g).mpr (contains g hr)))


theorem reflection_quotient [Finite G] [Infinite K] [FiniteDimensional K V]
    [FiniteDimensional K W] (faithful : Function.Injective ρ)
    (τ : Representation K (G ⧸ reflections ρ) W) (p : V → W)
    (he : ∀ g x, p (ρ g x) = τ (QuotientGroup.mk' (reflections ρ) g) (p x))
    (hs : ∀ x y, p x = p y → ∃ n ∈ reflections ρ, ρ n x = y)
    (hp : ∀ ℓ : Module.Dual K W, PolynomialOnLines (ℓ ∘ p)) :
    Function.Injective τ ∧ ∀ h, h ≠ 1 → 2 ≤ movedRank τ h :=
  residual_small ρ (reflections ρ) τ p he hs faithful hp
    (fun _ hg => Subgroup.subset_closure hg)

/-- Polynomial functions are the algebra generated by all linear forms. -/
def polyFunctions (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Subalgebra K (V → K) :=
  Algebra.adjoin K (Set.range (fun ℓ : Module.Dual K V => (ℓ : V → K)))

omit [IsAlgClosed K] in
theorem restrict_to_lines {f : V → K} (hf : f ∈ polyFunctions K V) :
    PolynomialOnLines f := by
  unfold polyFunctions at hf
  induction hf using Algebra.adjoin_induction with
  | mem l h =>
    obtain ⟨ℓ,rfl⟩ := h
    exact fun u v => ⟨C (ℓ u) + X * C (ℓ v), fun t => by simp; exact mul_comm _ _⟩
  | algebraMap c => exact fun u v => ⟨C c, fun t => eval_C⟩
  | add f g _ _ hf hg =>
    intro u v
    obtain ⟨p,hp⟩ := hf u v
    obtain ⟨q,hq⟩ := hg u v
    exact ⟨p+q,fun t => by rw [eval_add,hp,hq]; rfl⟩
  | mul f g _ _ hf hg =>
    intro u v
    obtain ⟨p,hp⟩ := hf u v
    obtain ⟨q,hq⟩ := hg u v
    exact ⟨p*q,fun t => by rw [eval_mul,hp,hq]; rfl⟩

omit [IsAlgClosed K] in
/-- Invariant polynomials separate distinct orbits. The separating
polynomial is the product over the subgroup of a translated linear form. -/
theorem orbit_separator [Finite G] [Infinite K] (L : Subgroup G) (x y : V)
    (hn : ¬ ∃ n ∈ L, ρ n x = y) :
    ∃ f ∈ polyFunctions K V, (∀ n ∈ L, ∀ z, f (ρ n z) = f z) ∧ f x ≠ 0 ∧ f y = 0 := by
  let _ := Fintype.ofFinite L
  have hd (n : L) : ρ n.val x - y ≠ 0 :=
    sub_ne_zero.mpr fun e => hn ⟨n.val,n.property,e⟩
  obtain ⟨ℓ,hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) _ hd
  let term : L → V → K := fun n z => ℓ (ρ n.val z) - ℓ y
  refine ⟨∏ n : L, term n, ?_, ?_, ?_, ?_⟩
  · apply Subalgebra.prod_mem
    intro n _
    have hm : (fun z => ℓ (ρ n.val z)) ∈ polyFunctions K V :=
      Algebra.subset_adjoin ⟨ℓ.comp (ρ n.val),rfl⟩
    exact (polyFunctions K V).sub_mem hm ((polyFunctions K V).algebraMap_mem (ℓ y))
  · intro n hn z
    rw [Finset.prod_apply, Finset.prod_apply]
    apply Fintype.prod_equiv (Equiv.mulRight (⟨n,hn⟩ : L))
    intro m
    change ℓ (ρ m.val (ρ n z)) - ℓ y = ℓ (ρ (m.val*n) z) - ℓ y
    rw [map_mul,mul_apply_eq_comp]
  · rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun n _ => by simpa only [term, map_sub] using hℓ n
  · rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : L))
    change ℓ (ρ 1 y) - ℓ y = 0
    rw [map_one ρ, one_apply_eq_self, sub_self]

/-- Every invariant polynomial descends as a polynomial in the chosen coordinates. -/
def coordinatesGenerate (L : Subgroup G) (p : V → W) : Prop :=
  ∀ f ∈ polyFunctions K V, (∀ n ∈ L, ∀ z, f (ρ n z) = f z) →
    ∃ q ∈ polyFunctions K W, ∀ z, f z = q (p z)

omit [IsAlgClosed K] in
theorem fibers_are_orbits [Finite G] [Infinite K] (L : Subgroup G)
    (gen : coordinatesGenerate ρ L π) (x y : V) (h : π x = π y) :
    ∃ n ∈ L, ρ n x = y := by
  by_contra hn
  obtain ⟨f,hf,inv,hx,hy⟩ := orbit_separator ρ L x y hn
  obtain ⟨q,_,he⟩ := gen f hf inv
  exact hx (by rw [he, h, ← he, hy])

/-- Reflection removal for an equivariant polynomial system of generators
of the reflection invariants. -/
theorem remove_reflections [Finite G] [Infinite K] [FiniteDimensional K V]
    [FiniteDimensional K W] (faithful : Function.Injective ρ)
    (τ : Representation K (G ⧸ reflections ρ) W) (p : V → W)
    (he : ∀ g x, p (ρ g x) = τ (QuotientGroup.mk' (reflections ρ) g) (p x))
    (hp : ∀ ℓ : Module.Dual K W, (ℓ ∘ p) ∈ polyFunctions K V)
    (gen : coordinatesGenerate ρ (reflections ρ) p) :
    Function.Injective τ ∧ ∀ h, h ≠ 1 → 2 ≤ movedRank τ h :=
  reflection_quotient ρ faithful τ p he (fibers_are_orbits ρ p _ gen)
    (fun ℓ => restrict_to_lines (hp ℓ))

end
end Nakai.Action
