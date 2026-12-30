module

public import Operators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Leading symbols and cancellation in normal order

The diagonal of a commutator symbol is computed on arbitrary words in
derivations. Normal ordering is treated over a commutative symbol algebra.
Its input consists of a first-order composition rule and a derivation on
coefficients preserving the linear fields. The bound on word length after
cancellation is a conclusion. Geometric lifting of a symbol is separate.
-/

@[expose] public section
namespace Nakai
noncomputable section

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- The first-order commutator is multiplication by the derivative. -/
theorem delta_derivation (d : Derivation K R R) (r : R) :
    deltaOp K R r d.toLinearMap = LinearMap.mulLeft K (d r) := by
  ext x
  change d (r*x) - r*d x = d r*x
  rw [d.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The part of the product rule specific to a first-order left factor. -/
theorem iter_derivation_comp (d : Derivation K R R) (P : Module.End K R)
    (r : R) (i : ℕ) :
    iterDelta (d.toLinearMap * P) (List.replicate (i+1) r) =
      d.toLinearMap * iterDelta P (List.replicate (i+1) r) +
      (i+1) • (d r • iterDelta P (List.replicate i r)) := by
  induction i generalizing P with
  | zero =>
    rw [List.replicate_succ, iterDelta, iterDelta, delta_product, delta_derivation,
      zero_add, one_smul]
    rfl
  | succ i ih =>
    rw [List.replicate_succ (n := i+1), iterDelta, iterDelta, delta_product, delta_derivation]
    change iterDelta (d.toLinearMap * deltaOp K R r P + d r • P) _ = _
    rw [iter_add, iter_smul, ih, add_assoc, succ_nsmul _ (i+1)]
    rfl

theorem top_derivation_comp {i : ℕ} (d : Derivation K R R) (P : Module.End K R)
    (hP : P ∈ diffOrder K R i) (r : R) :
    topSymbol (d.toLinearMap * P) (List.replicate (i+1) r) =
      ((i+1 : ℕ) : R) * (d r * topSymbol P (List.replicate i r)) := by
  unfold topSymbol
  rw [iter_derivation_comp, order_iff_iter_delta.mp hP _ (List.length_replicate ..),
    mul_zero, zero_add, ← Nat.cast_smul_eq_nsmul R, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]

def derivWord (l : List (Derivation K R R)) : Module.End K R :=
  (l.map Derivation.toLinearMap).prod

theorem deriv_word_order (l : List (Derivation K R R)) :
    derivWord l ∈ diffOrder K R l.length := by
  induction l with
  | nil => exact order_zero_iff.mpr ⟨1, by ext x; simp [derivWord]⟩
  | cons d l ih =>
    rw [List.length_cons, Nat.add_comm]
    exact product_order (deriv_order_one d) ih

/-- Diagonal formula for any word, valid even in positive characteristic. -/
theorem deriv_word_symbol (l : List (Derivation K R R)) (r : R) :
    topSymbol (derivWord l) (List.replicate l.length r) =
      (l.length.factorial : R) * (l.map fun d => d r).prod := by
  induction l with
  | nil => simp [derivWord, topSymbol, iterDelta]
  | cons d l ih =>
    change topSymbol (d.toLinearMap * derivWord l) (List.replicate (l.length+1) r) = _
    rw [top_derivation_comp d _ (deriv_word_order l), ih, List.length_cons, List.map_cons,
      List.prod_cons, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Data of a coefficient connection and normal ordering. Neither a kernel
statement nor any generation or lifting result is part of this structure. -/
structure NormalOrder (K R A : Type*) [CommRing K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra R A] [Algebra K A] where
  field : Derivation K R R → A
  op : A →ₗ[R] Module.End K R
  unit : op 1 = 1
  conn : Derivation K R R → Derivation K A A
  scalar : ∀ d r, conn d (algebraMap R A r) = algebraMap R A (d r)
  linear : ∀ d e, ∃ v, conn d (field e) = field v
  compose : ∀ d a, d.toLinearMap * op a = op (field d * a) + op (conn d a)

namespace NormalOrder
variable {A : Type*} [CommRing A] [Algebra R A] [Algebra K A] (N : NormalOrder K R A)

/-- Degree-i products over the coefficient ring, including the empty product. -/
def products : ℕ → Submodule R A
  | 0 => Submodule.span R {1}
  | i+1 => Submodule.span R {x | ∃ d a, a ∈ products i ∧ N.field d * a = x}

theorem unit_product : (1 : A) ∈ N.products 0 :=
  Submodule.subset_span (Set.mem_singleton _)

theorem prepend (d : Derivation K R R) {a : A} {i : ℕ} (ha : a ∈ N.products i) :
    N.field d * a ∈ N.products (i+1) :=
  Submodule.subset_span ⟨d, a, ha, rfl⟩

theorem conn_smul (d : Derivation K R R) (r : R) (a : A) :
    N.conn d (r • a) = r • N.conn d a + d r • a := by
  rw [Algebra.smul_def, Derivation.leibniz, N.scalar, smul_eq_mul, smul_eq_mul,
    Algebra.smul_def, Algebra.smul_def, mul_comm a]

/-- Differentiating the coefficients stays in the same product space, even
when a symbol is given as an arbitrary linear combination of products. -/
theorem conn_products (d : Derivation K R R) {i : ℕ} {a : A} (ha : a ∈ N.products i) :
    N.conn d a ∈ N.products i := by
  induction i generalizing a with
  | zero =>
    rw [products, Submodule.mem_span_singleton] at ha
    obtain ⟨r,rfl⟩ := ha
    rw [N.conn_smul, Derivation.map_one_eq_zero, smul_zero, zero_add]
    exact Submodule.smul_mem _ _ N.unit_product
  | succ i ih =>
    rw [products] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e,a,ha,rfl⟩ := hx
      obtain ⟨v,hv⟩ := N.linear d e
      rw [Derivation.leibniz, hv, smul_eq_mul, smul_eq_mul, mul_comm a]
      exact Submodule.add_mem _ (N.prepend e (ih ha)) (N.prepend v ha)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x hx ihx =>
      rw [N.conn_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ ihx) (Submodule.smul_mem _ _ hx)

/-- Each normally ordered product lies both in the generated subring and
in the correct piece of the differential filtration. -/
theorem product_realized {i : ℕ} {a : A} (ha : a ∈ N.products i) :
    N.op a ∈ generatedSpace K R ⊓ diffOrder K R i := by
  induction i generalizing a with
  | zero =>
    rw [products, Submodule.mem_span_singleton] at ha
    obtain ⟨r,rfl⟩ := ha
    rw [map_smul, N.unit]
    exact Submodule.smul_mem _ r
      ⟨(generatedRing K R).one_mem, order_zero_iff.mpr ⟨1, by ext x; simp⟩⟩
  | succ i ih =>
    rw [products] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e,a,ha,rfl⟩ := hx
      rw [eq_sub_of_add_eq (N.compose e a).symm]
      apply Submodule.sub_mem
      · refine ⟨(generatedRing K R).mul_mem (deriv_generated K R e) (ih ha).1, ?_⟩
        rw [Nat.add_comm]
        exact product_order (deriv_order_one e) (ih ha).2
      · have h := ih (N.conn_products e ha)
        exact ⟨h.1, order_mono K R (Nat.le_succ i) h.2⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Diagonal symbol formula for normal products. Lower terms from the
coefficient connection disappear in the highest commutator. -/
theorem product_diag (r : R) (ev : A →ₐ[R] R) (he : ∀ d, ev (N.field d) = d r)
    {i : ℕ} {a : A} (ha : a ∈ N.products i) :
    topSymbol (N.op a) (List.replicate i r) = (i.factorial : R) * ev a := by
  induction i generalizing a with
  | zero =>
    rw [products, Submodule.mem_span_singleton] at ha
    obtain ⟨c,rfl⟩ := ha
    simp [map_smul, N.unit, topSymbol, iterDelta]
  | succ i ih =>
    rw [products] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e,a,ha,rfl⟩ := hx
      have hsmall := (N.product_realized (N.conn_products e ha)).2
      have hz := (symbol_vanish_iff (order_mono K R (Nat.le_succ i) hsmall)).mpr
        hsmall (List.replicate (i+1) r) (List.length_replicate ..)
      have hc := top_derivation_comp e _ (N.product_realized ha).2 r
      rw [N.compose, topSymbol, iter_add, LinearMap.add_apply, ← topSymbol, ← topSymbol, hz,
        add_zero, ih ha] at hc
      rw [hc, map_mul, he, Nat.factorial_succ, Nat.cast_mul]
      ring
    | zero => rw [map_zero, map_zero, mul_zero, topSymbol, iter_delta_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy =>
      rw [map_add, map_add, topSymbol, iter_add, LinearMap.add_apply, ← topSymbol, ← topSymbol,
        hx, hy, mul_add]
    | smul c x _ hx =>
      rw [map_smul, map_smul, topSymbol, iter_smul, LinearMap.smul_apply, ← topSymbol, hx,
        smul_eq_mul, smul_eq_mul]
      ring

/-- Sums of normal products of degrees at most i. -/
def bounded : ℕ → Submodule R (Module.End K R)
  | 0 => (N.products 0).map N.op
  | i+1 => bounded i ⊔ (N.products (i+1)).map N.op

theorem bounded_mono : Monotone N.bounded := by
  apply monotone_nat_of_le_succ
  intro i
  rw [bounded]
  exact le_sup_left

theorem bounded_mem {i : ℕ} {a : A} (ha : a ∈ N.products i) :
    N.op a ∈ N.bounded i := by
  cases i with
  | zero => exact ⟨a, ha, rfl⟩
  | succ i =>
    rw [bounded]
    exact Submodule.mem_sup_right ⟨a, ha, rfl⟩

theorem bounded_le (i : ℕ) : N.bounded i ≤ generatedSpace K R ⊓ diffOrder K R i := by
  induction i with
  | zero =>
    rintro _ ⟨a,ha,rfl⟩
    exact N.product_realized ha
  | succ i ih =>
    rw [bounded]
    refine sup_le (ih.trans (inf_le_inf_left _ (order_mono K R (Nat.le_succ i)))) ?_
    rintro _ ⟨a,ha,rfl⟩
    exact N.product_realized ha

theorem left_field (d : Derivation K R R) {i : ℕ} {P : Module.End K R}
    (hP : P ∈ N.bounded i) : d.toLinearMap * P ∈ N.bounded (i+1) := by
  have step (j : ℕ) (a : A) (ha : a ∈ N.products j) :
      d.toLinearMap * N.op a ∈ N.bounded (j+1) := by
    rw [N.compose]
    exact Submodule.add_mem _ (N.bounded_mem (N.prepend d ha))
      (N.bounded_mono (Nat.le_succ j) (N.bounded_mem (N.conn_products d ha)))
  induction i generalizing P with
  | zero =>
    obtain ⟨a,ha,rfl⟩ := hP
    exact step _ _ ha
  | succ i ih =>
    rw [bounded, Submodule.mem_sup] at hP
    obtain ⟨Q,hQ,_,⟨a,ha,rfl⟩,rfl⟩ := hP
    rw [mul_add]
    exact Submodule.add_mem _ (N.bounded_mono (Nat.le_succ _) (ih hQ)) (step _ _ ha)

/-- Closing under all words requires only closure under left multiplication
by generators. There is no order bound on the input word. -/
theorem generated_bounded {P : Module.End K R} (hP : P ∈ generatedRing K R) :
    ∃ i, P ∈ N.bounded i := by
  suffices step : ∀ Q : Module.End K R, (∃ i, Q ∈ N.bounded i) → ∃ i, P * Q ∈ N.bounded i by
    simpa only [mul_one] using step 1 ⟨0, N.unit ▸ N.bounded_mem N.unit_product⟩
  induction hP using Subring.closure_induction with
  | mem P h =>
    rintro Q ⟨i,hi⟩
    rcases h with ⟨r,rfl⟩ | ⟨d,rfl⟩
    · exact ⟨i, (N.bounded i).smul_mem r hi⟩
    · exact ⟨i+1, N.left_field d hi⟩
  | zero =>
    intro Q _
    rw [zero_mul]
    exact ⟨0, Submodule.zero_mem _⟩
  | one =>
    intro Q h
    rw [one_mul]
    exact h
  | add P Q _ _ ih ih' =>
    intro T ht
    obtain ⟨i,hi⟩ := ih T ht
    obtain ⟨j,hj⟩ := ih' T ht
    rw [add_mul]
    exact ⟨max i j, Submodule.add_mem _ (N.bounded_mono (le_max_left i j) hi)
      (N.bounded_mono (le_max_right i j) hj)⟩
  | neg P _ ih =>
    intro T ht
    obtain ⟨i,hi⟩ := ih T ht
    rw [show -P * T = -(P * T) by rfl]
    exact ⟨i, Submodule.neg_mem _ hi⟩
  | mul P Q _ _ ih ih' =>
    intro T ht
    rw [mul_assoc]
    exact ih _ (ih' T ht)

/-- A zero leading symbol of a homogeneous normal product forces the symbol
itself to vanish. It suffices that gradients separate products in characteristic
zero, without a lifting or generation assumption. -/
theorem leading_injective [IsDomain R] [CharZero R]
    (ev : R → A →ₐ[R] R) (he : ∀ r d, ev r (N.field d) = d r)
    (sep : ∀ i a, a ∈ N.products i → (∀ r, ev r a = 0) → a = 0)
    (i : ℕ) (a : A) (ha : a ∈ N.products i) (h : N.op a ∈ lowerOrder K R i) : a = 0 := by
  apply sep i a ha
  intro r
  have hz := (symbol_kernel (N.product_realized ha).2).mpr h
  have hd : topSymbol (N.op a) (List.replicate i r) = 0 :=
    congrFun hz ⟨_, List.length_replicate ..⟩
  rw [N.product_diag r (ev r) (he r) ha] at hd
  exact (mul_eq_zero.mp hd).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))

/-- Cancellation of arbitrarily long generated words, by removing the top
normal block one degree at a time. -/
theorem generated_intersection
    (inj : ∀ i a, a ∈ N.products i → N.op a ∈ lowerOrder K R i → a = 0)
    (j : ℕ) : generatedSpace K R ⊓ diffOrder K R j = N.bounded j := by
  refine le_antisymm ?_ (N.bounded_le j)
  rintro P ⟨hP,hj⟩
  obtain ⟨i,hi⟩ := N.generated_bounded hP
  induction i with
  | zero => exact N.bounded_mono (Nat.zero_le j) hi
  | succ i ih =>
    rcases le_or_gt (i+1) j with h|h
    · exact N.bounded_mono h hi
    rw [bounded, Submodule.mem_sup] at hi
    obtain ⟨Q,hQ,_,⟨a,ha,rfl⟩,heq⟩ := hi
    have hsmall := order_mono K R (Nat.le_of_lt_succ h) hj
    have ha' : N.op a ∈ diffOrder K R i := by
      rw [← heq] at hsmall
      exact (Submodule.add_mem_iff_right _ (N.bounded_le i hQ).2).mp hsmall
    rw [inj _ _ ha ha', map_zero, add_zero] at heq
    apply ih
    rwa [← heq]

/-- Lower degrees disappear in the obstruction quotient. -/
theorem denominator
    (inj : ∀ i a, a ∈ N.products i → N.op a ∈ lowerOrder K R i → a = 0) (j : ℕ) :
    lowerOrder K R j ⊔ (generatedSpace K R ⊓ diffOrder K R j) =
      lowerOrder K R j ⊔ (N.products j).map N.op := by
  rw [N.generated_intersection inj]
  cases j with
  | zero => rfl
  | succ j =>
    rw [bounded, lowerOrder, ← sup_assoc, sup_eq_left.mpr ((N.bounded_le j).trans inf_le_right)]

end NormalOrder

/-- A comparison of subquotients via an ambient linear map, without
requiring that ambient map to be either injective or surjective. -/
theorem subQuotComparison {A M : Type*} [AddCommGroup A] [AddCommGroup M]
    [Module R A] [Module R M] (f : A →ₗ[R] M)
    (U T : Submodule R A) (D W : Submodule R M)
    (ord : ∀ a ∈ U, f a ∈ D)
    (ker : ∀ a ∈ U, f a ∈ W ↔ a ∈ T)
    (lift : ∀ p ∈ D, ∃ a ∈ U, p - f a ∈ W) :
    Nonempty (subQuot D W ≃ₗ[R] subQuot U T) := by
  let t : U →ₗ[R] D := f.restrict ord
  let w := W.comap D.subtype
  let g := w.mkQ.comp t
  have hk : g.ker = T.comap U.subtype := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ker x.val x.property
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨p, rfl⟩ := w.mkQ_surjective x
    obtain ⟨a, ha, h⟩ := lift _ p.property
    refine ⟨⟨a,ha⟩, Eq.symm ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h
  exact ⟨(g.quotKerEquivOfSurjective hs).symm.trans (Submodule.quotEquivOfEq _ _ hk)⟩

namespace NormalOrder
variable {A : Type*} [CommRing A] [Algebra R A] [Algebra K A] (N : NormalOrder K R A)

/-- The kernel is exactly the product space without assuming surjectivity
of the leading-symbol lift. -/
theorem obstruction_kernel (j : ℕ) (U : Submodule R A)
    (inc : N.products j ≤ U)
    (faith : ∀ a ∈ U, N.op a ∈ lowerOrder K R j → a = 0)
    (inj : ∀ i a, a ∈ N.products i → N.op a ∈ lowerOrder K R i → a = 0)
    (a : A) (ha : a ∈ U) :
    N.op a ∈ lowerOrder K R j ⊔ (generatedSpace K R ⊓ diffOrder K R j) ↔
      a ∈ N.products j := by
  rw [N.denominator inj]
  constructor
  · rw [Submodule.mem_sup]
    rintro ⟨t, ht, _, ⟨p,hp,rfl⟩, heq⟩
    have he : a = p := by
      apply sub_eq_zero.mp
      apply faith _ (U.sub_mem ha (inc hp))
      rwa [map_sub, ← heq, add_sub_cancel_right]
    rwa [he]
  · exact fun hx => Submodule.mem_sup_right ⟨_,hx,rfl⟩

/-- The quotient comparison of (1) uses leading-symbol lifting only in
degree j. It does not assume generation of any lower-order differential piece. -/
theorem obstruction_equiv (j : ℕ) (U : Submodule R A)
    (ord : ∀ a ∈ U, N.op a ∈ diffOrder K R j)
    (inc : N.products j ≤ U)
    (faith : ∀ a ∈ U, N.op a ∈ lowerOrder K R j → a = 0)
    (inj : ∀ i a, a ∈ N.products i → N.op a ∈ lowerOrder K R i → a = 0)
    (lift : ∀ P ∈ diffOrder K R j, ∃ a ∈ U, P - N.op a ∈ lowerOrder K R j) :
    Nonempty (Obstruction K R j ≃ₗ[R] subQuot U (N.products j)) := by
  apply subQuotComparison N.op U (N.products j) (diffOrder K R j)
    (lowerOrder K R j ⊔ (generatedSpace K R ⊓ diffOrder K R j)) ord
    (N.obstruction_kernel j U inc faith inj)
  intro P hP
  obtain ⟨a,ha,h⟩ := lift P hP
  exact ⟨a,ha, Submodule.mem_sup_left h⟩

end NormalOrder

section Polarization
open Polynomial

/-- Expansion of the iterated commutator along x + n y, with n an
indeterminate. Only natural values of n are needed for interpolation. -/
def symbolLine (x y : R) (P : Module.End K R) : ℕ → R[X]
  | 0 => C (P 1)
  | i+1 => symbolLine x y (deltaOp K R x P) i + X * symbolLine x y (deltaOp K R y P) i

theorem symbolLine_eval (x y : R) (P : Module.End K R) (i n : ℕ)
    (hP : P ∈ diffOrder K R i) :
    (symbolLine x y P i).eval (n : R) = topSymbol P (List.replicate i (x + n • y)) := by
  induction i generalizing P with
  | zero => simp [symbolLine, topSymbol, iterDelta]
  | succ i ih =>
    let l := List.replicate i (x + n • y)
    obtain ⟨d,hd⟩ := symbol_is_derivation hP [] l (by simp [l])
    have h (r : R) : topSymbol (deltaOp K R r P) l = d r := hd r
    rw [symbolLine, eval_add, eval_mul, eval_X, ih _ (order_succ_iff.mp hP x),
      ih _ (order_succ_iff.mp hP y), List.replicate_succ]
    change topSymbol (deltaOp K R x P) l + (n : R) * topSymbol (deltaOp K R y P) l =
      topSymbol (deltaOp K R (x + n • y) P) l
    rw [h, h, h, map_add, map_nsmul, nsmul_eq_mul]

theorem symbolLine_constant (x y : R) (P : Module.End K R) (i : ℕ) :
    (symbolLine x y P i).coeff 0 = topSymbol P (List.replicate i x) := by
  induction i generalizing P with
  | zero => simp [symbolLine, topSymbol, iterDelta]
  | succ i ih =>
    rw [symbolLine, coeff_add, coeff_X_mul_zero, add_zero, ih]
    rfl

theorem symbolLine_linear (x y : R) (P : Module.End K R) (i : ℕ) :
    (symbolLine x y P (i+1)).coeff 1 =
      ((i+1 : ℕ) : R) * topSymbol (deltaOp K R y P) (List.replicate i x) := by
  induction i generalizing P with
  | zero =>
    rw [symbolLine, coeff_add, coeff_X_mul _ 0, symbolLine_constant, symbolLine]
    simp
  | succ i ih =>
    rw [symbolLine, coeff_add, coeff_X_mul _ 0, symbolLine_constant, ih, delta_commute P y x]
    have he : topSymbol (deltaOp K R x (deltaOp K R y P)) (List.replicate i x) =
        topSymbol (deltaOp K R y P) (List.replicate (i+1) x) := rfl
    rw [he, Nat.cast_succ (i+1), add_mul, one_mul]

variable [IsDomain R] [CharZero R]

/-- Polarization by extracting the linear coefficient along every integral
line. This does not require the coefficient algebra to contain the rationals. -/
theorem diagonal_vanish {P : Module.End K R} {i : ℕ} (hP : P ∈ diffOrder K R i)
    (h : ∀ r, topSymbol P (List.replicate i r) = 0) (l : List R) (hl : l.length = i) :
    topSymbol P l = 0 := by
  induction i generalizing P l with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl]
    exact h 0
  | succ i ih =>
    cases l with
    | nil => contradiction
    | cons y l =>
      apply ih (order_succ_iff.mp hP y) _ l (Nat.succ.inj hl)
      intro x
      have hz : symbolLine x y P (i+1) = 0 := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply (Set.infinite_range_of_injective (Nat.cast_injective (R := R))).mono
        rintro _ ⟨n,rfl⟩
        change (symbolLine x y P (i+1)).eval (n : R) = eval (n : R) 0
        rw [symbolLine_eval _ _ _ _ _ hP, h, eval_zero]
      have he := symbolLine_linear x y P i
      rw [hz, coeff_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))

theorem diagonal_kernel {P : Module.End K R} {i : ℕ} (hP : P ∈ diffOrder K R i) :
    (∀ r, topSymbol P (List.replicate i r) = 0) ↔ P ∈ lowerOrder K R i := by
  rw [← symbol_kernel hP]
  exact ⟨fun h => funext fun l => diagonal_vanish hP h l.1 l.2,
    fun h r => congrFun h ⟨List.replicate i r, List.length_replicate ..⟩⟩

end Polarization

section Frame
variable {σ : Type*} [Fintype σ] [IsDomain R] [CharZero R]

/-- Extract the top degree using a finite dual system of coordinates and
fields. The commutators on the right all have strictly smaller order. -/
theorem frame_remainder (x : σ → R) (D : σ → Derivation K R R)
    (frame : ∀ d : Derivation K R R, ∀ r, d r = ∑ i, D i r * d (x i))
    {j : ℕ} {P : Module.End K R} (hP : P ∈ diffOrder K R (j+1)) :
    ((j+1 : ℕ) : R) • P - ∑ i, (D i).toLinearMap * deltaOp K R (x i) P ∈
      diffOrder K R j := by
  have hmem : ((j+1 : ℕ) : R) • P - ∑ i, (D i).toLinearMap * deltaOp K R (x i) P ∈
      diffOrder K R (j+1) := by
    apply Submodule.sub_mem _ (Submodule.smul_mem _ _ hP)
    apply Submodule.sum_mem
    intro i _
    rw [Nat.add_comm]
    exact product_order (deriv_order_one (D i)) (order_succ_iff.mp hP (x i))
  apply (diagonal_kernel hmem).mp
  intro r
  let t := List.replicate j r
  obtain ⟨d,hd⟩ := symbol_is_derivation hP [] t (by simp [t])
  let l : {l : List R // l.length = j+1} := ⟨List.replicate (j+1) r,List.length_replicate ..⟩
  have he (i : σ) :
      symbolMap K R (j+1) ((D i).toLinearMap * deltaOp K R (x i) P) l =
        ((j+1 : ℕ) : R) * (D i r * d (x i)) :=
    (top_derivation_comp (D i) _ (order_succ_iff.mp hP (x i)) r).trans
      (congrArg (fun a => ((j+1 : ℕ) : R) * (D i r * a)) (hd (x i)))
  change symbolMap K R (j+1) (((j+1 : ℕ) : R) • P -
    ∑ i, (D i).toLinearMap * deltaOp K R (x i) P) l = 0
  have hr : symbolMap K R (j+1) P l = d r := hd r
  simp only [map_sub, map_smul, map_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, hr,
    smul_eq_mul, he, ← Finset.mul_sum, ← frame d r, sub_self]

/-- With invertible positive integers the dual system gives generation in
every order by induction. -/
theorem generated_of_frame (x : σ → R) (D : σ → Derivation K R R)
    (frame : ∀ d : Derivation K R R, ∀ r, d r = ∑ i, D i r * d (x i))
    (units : ∀ n : ℕ, 0 < n → IsUnit (n : R)) :
    IsDiffOpsGeneratedByDerivations K R := by
  unfold IsDiffOpsGeneratedByDerivations
  simp only [Set.iUnion_subset_iff, ← order_agrees]
  intro j
  change diffOrder K R j ≤ generatedSpace K R
  induction j with
  | zero => exact (order_mono K R (Nat.zero_le 1)).trans (generated_order_one K R)
  | succ j ih =>
    intro P hP
    have hr := ih (frame_remainder x D frame hP)
    have hp : ((j+1 : ℕ) : R) • P ∈ generatedSpace K R := by
      rw [← sub_add_cancel (((j+1 : ℕ) : R) • P)
        (∑ i, (D i).toLinearMap * deltaOp K R (x i) P)]
      apply Submodule.add_mem _ hr
      exact Submodule.sum_mem _ fun i _ =>
        (generatedRing K R).mul_mem (deriv_generated K R (D i)) (ih (order_succ_iff.mp hP (x i)))
    obtain ⟨u,hu⟩ := units (j+1) (Nat.succ_pos j)
    have h := Submodule.smul_mem _ (↑u⁻¹ : R) hp
    rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h

end Frame

section Polynomials
open MvPolynomial

variable (F σ : Type*) [Field F] [CharZero F] [Fintype σ]

omit [CharZero F] in
theorem polynomial_frame (d : Derivation F (MvPolynomial σ F) (MvPolynomial σ F))
    (r : MvPolynomial σ F) : d r = ∑ i, pderiv i r * d (X i) := by
  classical
  let E : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) := ∑ i, d (X i) • pderiv i
  have he (a : MvPolynomial σ F) : E a = ∑ i, pderiv i a * d (X i) := by
    change E.toLinearMap a = _
    unfold E
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hd : d = E := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [he, Finset.sum_eq_single i]
    · rw [pderiv_X_self, one_mul]
    · intro a _ h
      rw [pderiv_X_of_ne h.symm, zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  exact (congrArg (fun g : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) => g r) hd).trans
    (he r)

/-- The polynomial branch of the generation assertion for any finite set of
variables, with no hypotheses on invariant-theoretic lifting. -/
theorem polynomial_generated :
    IsDiffOpsGeneratedByDerivations F (MvPolynomial σ F) := by
  apply generated_of_frame X pderiv (polynomial_frame F σ)
  intro n hn
  have hu := (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hn.ne' : (n : F) ≠ 0)).map (algebraMap F (MvPolynomial σ F))
  rwa [map_natCast] at hu

theorem polynomial_obstruction (j : ℕ) :
    Subsingleton (Obstruction F (MvPolynomial σ F) j) :=
  (generated_iff_vanishing F (MvPolynomial σ F)).mp (polynomial_generated F σ) j

end Polynomials

section PolynomialSymbols

def diagonalMap (K R : Type*) [CommRing K] [CommRing R] [Algebra K R] (j : ℕ) :
    Module.End K R →ₗ[R] (R → R) where
  toFun P r := topSymbol P (List.replicate j r)
  map_add' P Q := by
    funext r
    rw [Pi.add_apply, topSymbol, iter_add, LinearMap.add_apply]
    rfl
  map_smul' c P := by
    funext r
    rw [RingHom.id_apply, Pi.smul_apply, topSymbol, iter_smul, LinearMap.smul_apply]
    rfl

/-- On a coordinate frame the diagonal symbols of degree j are precisely
the module of products of j coordinate derivatives evaluated at the same r. -/
theorem frame_symbols {σ : Type*} [Fintype σ] (x : σ → R) (D : σ → Derivation K R R)
    (frame : ∀ d : Derivation K R R, ∀ r, d r = ∑ i, D i r * d (x i))
    (units : ∀ n : ℕ, 0 < n → IsUnit (n : R)) (j : ℕ) :
    (diffOrder K R j).map (diagonalMap K R j) =
      (Submodule.span R (Set.range (fun i => fun r => D i r))) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero]
    ext f
    rw [Submodule.mem_one]
    constructor
    · rintro ⟨P,h,rfl⟩
      refine ⟨P 1, ?_⟩
      rfl
    · rintro ⟨r,rfl⟩
      refine ⟨LinearMap.mulLeft K r, order_zero_iff.mpr ⟨_,rfl⟩, ?_⟩
      funext a
      exact mul_one r
  | succ j ih =>
    rw [pow_succ', ← ih]
    apply le_antisymm
    · rintro _ ⟨P,hP,rfl⟩
      have he : diagonalMap K R (j+1) P =
          ∑ i, (fun r => D i r) * diagonalMap K R j (deltaOp K R (x i) P) := by
        funext r
        obtain ⟨d,hd⟩ := symbol_is_derivation hP [] (List.replicate j r) (by simp)
        rw [Finset.sum_apply]
        refine (hd r).trans ((frame d r).trans (Finset.sum_congr rfl ?_))
        intro i _
        exact congrArg (D i r * ·) (hd (x i)).symm
      rw [he]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.mul_mem_mul (Submodule.subset_span ⟨i,rfl⟩)
          ⟨_,order_succ_iff.mp hP (x i),rfl⟩
    · apply Submodule.mul_le.mpr
      rintro g hg _ ⟨P,hP,rfl⟩
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨i,rfl⟩ := hg
        obtain ⟨u,hu⟩ := units (j+1) (Nat.succ_pos j)
        have ho : (D i).toLinearMap * P ∈ diffOrder K R (j+1) := by
          rw [Nat.add_comm]
          exact product_order (deriv_order_one _) hP
        refine ⟨(↑u⁻¹ : R) • ((D i).toLinearMap * P), Submodule.smul_mem _ _ ho, ?_⟩
        rw [map_smul]
        funext r
        change (↑u⁻¹ : R) * topSymbol ((D i).toLinearMap * P) (List.replicate (j+1) r) =
          D i r * topSymbol P (List.replicate j r)
        rw [top_derivation_comp _ _ hP, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add g h _ _ hg hh => rw [add_mul]; exact Submodule.add_mem _ hg hh
      | smul c g _ hg => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hg

open MvPolynomial
variable (F σ : Type*) [Field F] [CharZero F] [Fintype σ]

/-- Evaluate a polynomial in symbol variables on the gradient of r. -/
def evalGradient :
    MvPolynomial σ (MvPolynomial σ F) →ₐ[MvPolynomial σ F] (MvPolynomial σ F → MvPolynomial σ F) :=
  aeval (fun i => fun r => pderiv i r)

omit [CharZero F] [Fintype σ] in
theorem evalGradient_apply (p : MvPolynomial σ (MvPolynomial σ F)) (r : MvPolynomial σ F) :
    evalGradient F σ p r = eval (fun i => pderiv i r) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [evalGradient, aeval_C, eval_C]
    rfl
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Pi.mul_apply, hp, map_mul, eval_X, evalGradient, aeval_X]

theorem evalGradient_injective : Function.Injective (evalGradient F σ) := by
  classical
  intro p q h
  have : Infinite F := Infinite.of_injective (fun n : ℕ => (n : F)) Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => Set.range (C : F →+* MvPolynomial σ F))
    (fun _ => Set.infinite_range_of_injective (C_injective ..))
  intro c hc
  choose a ha using fun i => hc i (Set.mem_univ i)
  let r := ∑ i, C (a i) * (X i : MvPolynomial σ F)
  have he : (fun i => pderiv i r) = c := by
    funext i
    unfold r
    rw [map_sum, Finset.sum_eq_single i]
    · rw [pderiv_C_mul, pderiv_X_self, mul_one, ha]
    · intro b _ hb
      rw [pderiv_C_mul, pderiv_X_of_ne hb, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have heq := congrFun h r
  rwa [evalGradient_apply, evalGradient_apply, he] at heq

/-- The diagonal principal symbols are precisely the evaluations of homogeneous
polynomials on gradients. -/
theorem polynomial_symbol_image (j : ℕ) :
    (diffOrder F (MvPolynomial σ F) j).map (diagonalMap F (MvPolynomial σ F) j) =
      (homogeneousSubmodule σ (MvPolynomial σ F) j).map (evalGradient F σ).toLinearMap := by
  have hu : ∀ n : ℕ, 0 < n → IsUnit (n : MvPolynomial σ F) := by
    intro n hn
    have h := (isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr hn.ne' : (n : F) ≠ 0)).map (algebraMap F (MvPolynomial σ F))
    rwa [map_natCast] at h
  rw [frame_symbols X pderiv (polynomial_frame F σ) hu,
    ← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, AlgHom.toLinearMap_apply, evalGradient, aeval_X]

theorem diagonal_equiv (K R : Type*) [CommRing K] [CommRing R] [Algebra K R]
    [IsDomain R] [CharZero R] (j : ℕ) :
    Nonempty (subQuot (diffOrder K R j) (lowerOrder K R j) ≃ₗ[R]
      (diffOrder K R j).map (diagonalMap K R j)) := by
  let D := diffOrder K R j
  let f := diagonalMap K R j
  let t : D →ₗ[R] D.map f := f.restrict fun x hx => ⟨x,hx,rfl⟩
  have ht : Function.Surjective t := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hk : t.ker = (lowerOrder K R j).comap D.subtype := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change diagonalMap K R j x.val = 0 ↔ x.val ∈ lowerOrder K R j
    rw [← diagonal_kernel x.property]
    exact funext_iff
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (t.quotKerEquivOfSurjective ht)⟩

/-- Associated graded piece of the actual Grothendieck filtration for the
finite polynomial ring, as a module over the polynomial ring itself. -/
theorem polynomial_symbols (j : ℕ) :
    Nonempty (subQuot (diffOrder F (MvPolynomial σ F) j) (lowerOrder F (MvPolynomial σ F) j)
      ≃ₗ[MvPolynomial σ F] homogeneousSubmodule σ (MvPolynomial σ F) j) := by
  obtain ⟨e⟩ := diagonal_equiv F (MvPolynomial σ F) j
  let g := Submodule.equivMapOfInjective (evalGradient F σ).toLinearMap
    (evalGradient_injective F σ) (homogeneousSubmodule σ (MvPolynomial σ F) j)
  exact ⟨(e.trans (LinearEquiv.ofEq _ _ (polynomial_symbol_image F σ j))).trans g.symm⟩

end PolynomialSymbols

namespace NormalOrder
variable {A : Type*} [CommRing A] [Algebra R A] [Algebra K A] (N : NormalOrder K R A)
    [IsDomain R] [CharZero R]

/-- Separation by gradients on the symbol algebra suffices for cancellation
of arbitrary long words. The directions need not give a coordinate frame. -/
theorem cancellation (ev : R → A →ₐ[R] R) (he : ∀ r d, ev r (N.field d) = d r)
    (sep : ∀ a, (∀ r, ev r a = 0) → a = 0) (j : ℕ) :
    generatedSpace K R ⊓ diffOrder K R j = N.bounded j :=
  N.generated_intersection (N.leading_injective ev he (fun _ a _ => sep a)) j

/-- Lifting only the diagonal values suffices for (1). The assumptions
here are equalities of scalar evaluations and a homogeneous degree bound.
No comparison of quotient modules or control of the lengths of words
is an input. -/
theorem gradient_quotient (ev : R → A →ₐ[R] R) (he : ∀ r d, ev r (N.field d) = d r)
    (sep : ∀ a, (∀ r, ev r a = 0) → a = 0)
    (j : ℕ) (U : Submodule R A)
    (ord : ∀ a ∈ U, N.op a ∈ diffOrder K R j)
    (inc : N.products j ≤ U)
    (principal : ∀ a ∈ U, ∀ r, topSymbol (N.op a) (List.replicate j r) =
      (j.factorial : R) * ev r a)
    (lift : ∀ P ∈ diffOrder K R j, ∃ a ∈ U, ∀ r, topSymbol P (List.replicate j r) =
      (j.factorial : R) * ev r a) :
    Nonempty (Obstruction K R j ≃ₗ[R] subQuot U (N.products j)) := by
  refine N.obstruction_equiv j U ord inc ?_ (N.leading_injective ev he (fun _ a _ => sep a)) ?_
  · intro a ha h
    apply sep
    intro r
    have hz := (diagonal_kernel (ord a ha)).mpr h r
    rw [principal a ha] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  · intro P hP
    obtain ⟨a,ha,h⟩ := lift P hP
    refine ⟨a,ha,(diagonal_kernel (Submodule.sub_mem _ hP (ord a ha))).mp ?_⟩
    intro r
    change diagonalMap K R j (P - N.op a) r = 0
    rw [map_sub, Pi.sub_apply]
    exact sub_eq_zero.mpr ((h r).trans (principal a ha r).symm)

end NormalOrder
end
end Nakai
