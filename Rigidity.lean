module
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Rigidity of the first obstruction

Section 6 uses a strict dimension bound for irreducible representations.
Here Schur's lemma and Jacobson density give surjectivity of the group algebra
action. The sum of all group elements lies in its kernel when the representation
has dimension greater than one. This argument also works in positive characteristic.
-/

@[expose] public section
namespace Nakai.Rigidity

open Module
open scoped MonoidAlgebra

variable {k G V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- On a finite-dimensional simple module every linear operator comes from
the acting algebra when the ground field is algebraically closed. -/
theorem realize_endomorphism (A : Type*) [Ring A] [Algebra k A] [Module A V]
    [IsScalarTower k A V] [IsSimpleModule A V] [FiniteDimensional k V] [IsAlgClosed k]
    (f : End k V) : ∃ a : A, ∀ v : V, a • v = f v := by
  have : Module.Finite (End A V) V := Module.Finite.of_restrictScalars_finite k _ _
  let f' : End (End A V) V := {
    toFun := f
    map_add' := map_add f
    map_smul' := by
      intro a v
      obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 a
      exact f.map_smul c v }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) f'
  exact ⟨a, fun v => LinearMap.congr_fun ha v⟩

variable [Group G] (ρ : Representation k G V)

/-- The linear span of the group action is the whole endomorphism algebra. -/
theorem action_surjective [ρ.IsIrreducible] [FiniteDimensional k V] [IsAlgClosed k] :
    Function.Surjective ρ.asAlgebraHom := by
  intro f
  let f' := ρ.asModuleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ ρ.asModuleEquiv.toLinearMap
  obtain ⟨a, ha⟩ := realize_endomorphism k[G] f'
  refine ⟨a, ?_⟩
  ext v
  simpa [f'] using congrArg ρ.asModuleEquiv (ha (ρ.asModuleEquiv.symm v))

/-- In an irreducible representation of dimension at least two, fixed vectors vanish. -/
theorem fixed_eq_zero [ρ.IsIrreducible] (hd : 2 ≤ finrank k V)
    {v : V} (h : ∀ g : G, ρ g v = v) : v = 0 := by
  by_contra hv
  let L : Subrepresentation ρ := {
    toSubmodule := Submodule.span k {v}
    apply_mem_toSubmodule := by
      intro g w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, h]
      exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩ }
  rcases eq_bot_or_eq_top L with hb | ht
  · have hm : v ∈ L := Submodule.mem_span_singleton_self v
    rw [hb] at hm
    exact hv hm
  · have hd' : finrank k V = 1 :=
      (finrank_eq_one_iff_of_ne_zero v hv).mpr (congrArg Subrepresentation.toSubmodule ht)
    omega

variable [Fintype G]

/-- The unnormalized averaging operator vanishes. -/
theorem sum_action_eq_zero [ρ.IsIrreducible] (hd : 2 ≤ finrank k V) :
    ∑ g : G, ρ g = 0 := by
  ext v
  apply fixed_eq_zero ρ hd
  intro g
  rw [LinearMap.sum_apply, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => by
    change _ = ρ (g * x) v
    rw [map_mul, mul_apply_eq_comp]

/-- Strict dimension bound from rank-nullity on the group algebra. -/
theorem irreducible_square [ρ.IsIrreducible] [FiniteDimensional k V] [IsAlgClosed k]
    (hd : 2 ≤ finrank k V) : (finrank k V)^2 ≤ Fintype.card G - 1 := by
  classical
  let F := ρ.asAlgebraHom.toLinearMap
  let z := ∑ g : G, MonoidAlgebra.single g (1 : k)
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg (fun x : k[G] => x.coeff 1) h
    simp [z, MonoidAlgebra.coeff_sum, Finsupp.single_apply] at he
  have hk : 1 ≤ finrank k (LinearMap.ker F) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro h
    have hm : z ∈ LinearMap.ker F := by
      rw [LinearMap.mem_ker]
      simp [z, F, sum_action_eq_zero ρ hd]
    rw [h] at hm
    exact hz hm
  have hr : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr (action_surjective ρ)
  have hcard : finrank k k[G] = Fintype.card G := by
    rw [(MonoidAlgebra.coeffLinearEquiv k).finrank_eq, Module.finrank_finsupp_self]
  have h := F.finrank_range_add_finrank_ker
  rw [hr, finrank_top, hcard, Module.finrank_linearMap] at h
  rw [pow_two]
  omega

/-- A symmetric power in rank at least two has dimension at least the
order of that power plus one. -/
theorem choose_lower {r δ : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ δ) :
    δ ≤ Nat.choose (r + δ - 2) (r - 1) := by
  rw [Nat.choose_symm_of_eq_add (b := δ - 1) (by omega)]
  have h := Nat.choose_le_choose (δ - 1) (show δ ≤ r + δ - 2 by omega)
  rw [Nat.choose_symm_of_eq_add (b := 1) (by omega), Nat.choose_one_right] at h
  exact h

/-- The numerical conclusion of A(4) for any irreducible representation
having the dimension of the preceding symmetric power. -/
theorem rigidity [ρ.IsIrreducible] [FiniteDimensional k V] [IsAlgClosed k]
    {r δ : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ δ)
    (hD : finrank k V = Nat.choose (r + δ - 2) (r - 1)) :
    Nat.choose (r + δ - 2) (r - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      δ ≤ Nat.sqrt (Fintype.card G - 1) := by
  have hδ := choose_lower hr hd
  have hsq := irreducible_square ρ (hD.symm ▸ (hd.trans hδ))
  rw [hD] at hsq
  refine ⟨hsq, Nat.le_sqrt.mpr ?_⟩
  rw [pow_two] at hsq
  exact (Nat.mul_le_mul hδ hδ).trans hsq

/-- Maschke gives a complementary invariant subspace. Its projection
would be a nonscalar intertwiner if both summands were nonzero. -/
theorem irreducible_of_commutant [CharZero k] (hd : 0 < finrank k V)
    (h : finrank k (ρ.IntertwiningMap ρ) = 1) : ρ.IsIrreducible := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : Nontrivial ρ.asModule := nontrivial_of_finrank_pos
    ((ρ.asModuleEquiv.finrank_eq).symm ▸ hd : 0 < finrank k ρ.asModule)
  rw [(Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).finrank_eq] at h
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  refine ⟨fun p => or_iff_not_imp_left.mpr fun hp => ?_⟩
  obtain ⟨q, hpq⟩ := exists_isCompl p
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : End k[G] ρ.asModule)
    one_ne_zero).mp h (p.projection q hpq)
  have hact (v : ρ.asModule) : c • v = (p.projection q hpq) v :=
    LinearMap.congr_fun hc v
  obtain ⟨x, hxp, hx⟩ := p.ne_bot_iff.mp hp
  have hc0 : c ≠ 0 := by
    intro he
    have hfix := hact x
    rw [he, zero_smul, Submodule.projection_apply_left hpq ⟨x, hxp⟩] at hfix
    exact hx hfix.symm
  have hq : q = ⊥ := by
    by_contra hn
    obtain ⟨y, hyq, hy⟩ := q.ne_bot_iff.mp hn
    exact (smul_eq_zero.mp ((hact y).trans
      (Submodule.projection_apply_right hpq ⟨y, hyq⟩))).elim hc0 hy
  simpa [hq] using hpq.sup_eq_top

/-- The coordinate space of homogeneous degree-i symbols in r variables.
A basis index is a multiset of i labels among r labels. -/
abbrev Symbols (k : Type*) (r i : ℕ) := Sym (Fin r) i → k

theorem symbols_dimension (k : Type*) [Field k] {r δ : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ δ) :
    finrank k (Symbols k r (δ - 1)) = Nat.choose (r + δ - 2) (r - 1) := by
  rw [Module.finrank_pi, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show r + (δ - 1) - 1 = r + δ - 2 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- The rigidity estimate from the diagonal endomorphism-space test.
Only the action on the homogeneous symbols of degree δ - 1 is needed. -/
theorem diagonal_bound [IsAlgClosed k] [CharZero k]
    {r δ : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ δ)
    (σ : Representation k G (Symbols k r (δ - 1)))
    (h : finrank k (σ.IntertwiningMap σ) = 1) :
    Nat.choose (r + δ - 2) (r - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      δ ≤ Nat.sqrt (Fintype.card G - 1) := by
  have hD := symbols_dimension k hr hd
  have : σ.IsIrreducible := irreducible_of_commutant σ (by
    rw [hD]
    exact lt_of_lt_of_le (by omega : 0 < δ) (choose_lower hr hd)) h
  exact rigidity σ hr hd hD

/-- For actions on the homogeneous components with scalar commutant in
degree one, the first departure from a one-dimensional commutant exists
and satisfies both bounds. No assumption on the later actions is needed. -/
theorem first_diagonal_departure [IsAlgClosed k] [CharZero k]
    {r : ℕ} (hr : 2 ≤ r) (σ : (i : ℕ) → Representation k G (Symbols k r i))
    (h₁ : finrank k ((σ 1).IntertwiningMap (σ 1)) = 1) :
    ∃ d, IsLeast {i : ℕ | 0 < i ∧ finrank k ((σ i).IntertwiningMap (σ i)) ≠ 1} d ∧
      2 ≤ d ∧ Nat.choose (r + d - 2) (r - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      d ≤ Nat.sqrt (Fintype.card G - 1) := by
  classical
  let bad (i : ℕ) := 0 < i ∧ finrank k ((σ i).IntertwiningMap (σ i)) ≠ 1
  have b (n : ℕ) (hn : 0 < n) (hok : ¬bad n) :
      Nat.choose (r + (n + 1) - 2) (r - 1) ^ 2 ≤ Fintype.card G - 1 ∧
      n + 1 ≤ Nat.sqrt (Fintype.card G - 1) := by
    have ht : finrank k ((σ n).IntertwiningMap (σ n)) = 1 :=
      Classical.byContradiction fun h => hok ⟨hn, h⟩
    exact diagonal_bound (δ := n + 1) hr (by omega) (σ n) ht
  have hex : ∃ n, bad n := by
    refine ⟨Nat.sqrt (Fintype.card G - 1) + 1, ?_⟩
    by_contra hn
    have := (b _ (Nat.succ_pos _) hn).2
    omega
  have hs := Nat.find_spec hex
  have htwo : 2 ≤ Nat.find hex := by
    have hp := hs.1
    have hne : Nat.find hex ≠ 1 := by
      intro he
      rw [he] at hs
      exact hs.2 h₁
    omega
  refine ⟨_, ⟨hs, fun _ hi => Nat.find_min' hex hi⟩, htwo, ?_⟩
  have h := b (Nat.find hex - 1) (by omega) (Nat.find_min hex (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at h
  exact h

end Nakai.Rigidity
