module
public import Descent
public import Coinvariant
public import SymbolLength
public import Operators
public import Fiber
public import Euler
public import Rigidity
public import RigidityOrbit
public import RigiditySymbols
public import Generators
public import GeneratorsSpan
public import Elimination
public import Lengths
public import Coefficients
public import Period
public import Stabilizers
public import GeneratorsInvariant
public import Minimal
public import Quasi
public import Hilbert
public import RigidityBridge

/-! Reference statements, with proofs over the checked modules. -/
@[expose] public section
namespace Nakai.Verified

universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8
open scoped Polynomial PowerSeries

theorem order_agrees :
  ∀ (K : Type u_1) (R : Type u_2) [_inst : CommRing K] [_inst_1 : CommRing R] [_inst_2 : Algebra K R]
    (i : ℕ), ↑(Nakai.diffOrder K R i) = Nakai.grothendieckDiffOps K R i :=
  by exact @Nakai.order_agrees

theorem order_one_iff :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R] [_inst_2 : Algebra K R]
    {P : Module.End K R}, P ∈ Nakai.diffOrder K R 1 ↔ ∃ (r : R) (d : Derivation K R R), P = LinearMap.mulLeft K r + d.toLinearMap :=
  by exact @Nakai.order_one_iff

theorem low_obstruction :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R] {j : ℕ}, j ≤ 1 → Subsingleton (Nakai.Obstruction K R j) :=
  by exact @Nakai.low_obstruction

theorem generated_iff_vanishing :
  ∀ (K : Type u_1) (R : Type u_2) [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R], Nakai.IsDiffOpsGeneratedByDerivations K R ↔ ∀ (i : ℕ), Subsingleton (Nakai.Obstruction K R i) :=
  by exact @Nakai.generated_iff_vanishing

theorem product_order :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R] [_inst_2 : Algebra K R]
    {P Q : Module.End K R} {m n : ℕ},
    P ∈ Nakai.diffOrder K R m → Q ∈ Nakai.diffOrder K R n → P * Q ∈ Nakai.diffOrder K R (m + n) :=
  by exact @Nakai.product_order

theorem generated_finite_order :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R] {P : Module.End K R}, P ∈ Nakai.generatedRing K R → ∃ i, P ∈ Nakai.diffOrder K R i :=
  by exact @Nakai.generated_finite_order

theorem order_iff_iter_delta :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R] {P : Module.End K R} {j : ℕ},
    P ∈ Nakai.diffOrder K R j ↔ ∀ (l : List R), l.length = j + 1 → Nakai.iterDelta P l = 0 :=
  by exact @Nakai.order_iff_iter_delta

theorem symbol_symmetry :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R] (P : Module.End K R) {l l' : List R}, l.Perm l' → Nakai.topSymbol P l = Nakai.topSymbol P l' :=
  by exact @Nakai.symbol_symmetry

theorem symbol_vanish_iff :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R] {P : Module.End K R} {j : ℕ},
    P ∈ Nakai.diffOrder K R (j + 1) →
      ((∀ (l : List R), l.length = j + 1 → Nakai.topSymbol P l = 0) ↔ P ∈ Nakai.diffOrder K R j) :=
  by exact @Nakai.symbol_vanish_iff

theorem symbol_is_derivation :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R] {P : Module.End K R} {j : ℕ},
    P ∈ Nakai.diffOrder K R (j + 1) →
      ∀ (u v : List R), u.length + v.length = j → ∃ d : Derivation K R R, ∀ (a : R), Nakai.topSymbol P (u ++ a :: v) = d a :=
  by exact @Nakai.symbol_is_derivation

theorem obstruction_symbol_quotient :
  ∀ (K : Type u_1) (R : Type u_2) [_inst : CommRing K] [_inst_1 : CommRing R]
    [_inst_2 : Algebra K R] (i : ℕ),
    Nonempty (Nakai.Obstruction K R i ≃ₗ[R] Nakai.subQuot (Nakai.symbols K R i) (Nakai.generatedSymbols K R i)) :=
  by exact @Nakai.obstruction_symbol_quotient

theorem defect_dim :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A]
    (U : Nakai.Pieces F A) (j : ℕ) [FiniteDimensional F ↥(U.part j)], Module.finrank F (U.defect j) = U.b j :=
  by exact @Nakai.Pieces.defect_dim

theorem positive_iff_nontrivial :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A]
    [_inst_2 : Algebra F A] (U : Nakai.Pieces F A) (j : ℕ) [FiniteDimensional F ↥(U.part j)],
    0 < U.b j ↔ Nontrivial (U.defect j) :=
  by exact @Nakai.Pieces.positive_iff_nontrivial

theorem first_b :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A]
    (U : Nakai.Pieces F A), U.b 1 = 0 :=
  by exact @Nakai.Pieces.first_b

theorem image_productSpace :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A]
    [_inst_2 : Algebra F A] (U : Nakai.Pieces F A) {B : Type u_3} [_inst_3 : CommRing B] [_inst_4 : Algebra F B]
    (V : Nakai.Pieces F B) (f : A →ₐ[F] B) (hf : ∀ (i : ℕ), ∀ x ∈ U.part i, f x ∈ V.part i) (j : ℕ),
    Function.Surjective ⇑(U.reduce V f hf 1) → Submodule.map (U.reduce V f hf j) (U.productSpace j) = V.productSpace j :=
  by exact @Nakai.Pieces.image_productSpace

theorem fiber_dim :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A]
    (U : Nakai.Pieces F A) {B : Type u_3} [_inst_3 : CommRing B] [_inst_4 : Algebra F B] (V : Nakai.Pieces F B)
    (f : A →ₐ[F] B) (hf : ∀ (i : ℕ), ∀ x ∈ U.part i, f x ∈ V.part i) (j : ℕ) [FiniteDimensional F ↥(V.part j)],
    Function.Surjective ⇑(U.reduce V f hf 1) →
      Function.Surjective ⇑(U.reduce V f hf j) → Module.finrank F (U.fiber V f hf j) = V.b j :=
  by exact @Nakai.Pieces.fiber_dim

theorem fixed_surjective :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A]
    [_inst_2 : Algebra F A] (U : Nakai.Pieces F A) {B : Type u_3} [_inst_3 : CommRing B] [_inst_4 : Algebra F B]
    (V : Nakai.Pieces F B) (f : A →ₐ[F] B) (hf : ∀ (i : ℕ), ∀ x ∈ U.part i, f x ∈ V.part i) {G : Type u_4}
    [_inst_5 : Group G] (ρ : G →* A →ₐ[F] A) (σ : G →* B →ₐ[F] B) (heq : ∀ (g : G) (x : A), f ((ρ g) x) = (σ g) (f x))
    [Fintype G],
    (∀ (g : G) (i : ℕ), ∀ x ∈ U.part i, (ρ g) x ∈ U.part i) →
      ∀ [CharZero F] (i : ℕ),
        Function.Surjective ⇑(U.reduce V f hf i) → Function.Surjective ⇑((U.fixed ρ).reduce (V.fixed σ) f (U.maps_fixed V f hf ρ σ heq) i) :=
  by exact @Nakai.Pieces.fixed_surjective

theorem fixed_kernel :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A]
    [_inst_2 : Algebra F A] (U : Nakai.Pieces F A) {B : Type u_3} [_inst_3 : CommRing B] [_inst_4 : Algebra F B]
    (V : Nakai.Pieces F B) (f : A →ₐ[F] B) (hf : ∀ (i : ℕ), ∀ x ∈ U.part i, f x ∈ V.part i) {G : Type u_4}
    [_inst_5 : Group G] (ρ : G →* A →ₐ[F] A) (σ : G →* B →ₐ[F] B) (heq : ∀ (g : G) (x : A), f ((ρ g) x) = (σ g) (f x))
    [Fintype G],
    (∀ (g : G) (i : ℕ), ∀ x ∈ U.part i, (ρ g) x ∈ U.part i) →
      ∀ [CharZero F] (S : Set A),
        (∀ s ∈ S, ∀ (g : G), (ρ g) s = s) →
          ∀ (j : ℕ),
            (U.reduce V f hf j).ker = U.multipleSpace S j →
              ((U.fixed ρ).reduce (V.fixed σ) f (U.maps_fixed V f hf ρ σ heq) j).ker = (U.fixed ρ).multipleSpace S j :=
  by exact @Nakai.Pieces.fixed_kernel

theorem fixed_fiber_dim :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A]
    [_inst_2 : Algebra F A] (U : Nakai.Pieces F A) {B : Type u_3} [_inst_3 : CommRing B] [_inst_4 : Algebra F B]
    (V : Nakai.Pieces F B) (f : A →ₐ[F] B) (hf : ∀ (i : ℕ), ∀ x ∈ U.part i, f x ∈ V.part i) {G : Type u_4}
    [_inst_5 : Group G] (ρ : G →* A →ₐ[F] A) (σ : G →* B →ₐ[F] B),
    (∀ (g : G) (x : A), f ((ρ g) x) = (σ g) (f x)) →
      ∀ [Fintype G],
        (∀ (g : G) (i : ℕ), ∀ x ∈ U.part i, (ρ g) x ∈ U.part i) →
          ∀ [CharZero F] (S : Set A),
            (∀ s ∈ S, ∀ (g : G), (ρ g) s = s) →
              ∀ (j : ℕ) [FiniteDimensional F ↥((V.fixed σ).part j)],
                Function.Surjective ⇑(U.reduce V f hf 1) →
                  Function.Surjective ⇑(U.reduce V f hf j) →
                    (U.reduce V f hf j).ker = U.multipleSpace S j →
                      Module.finrank F ((U.fixed ρ).reducedDefect S j) = (V.fixed σ).b j :=
  by exact @Nakai.Pieces.fixed_fiber_dim

theorem iterated_commutator :
  ∀ {F : Type u_1} {M : Type u_2} [_inst : Field F] [_inst_1 : AddCommGroup M]
    [_inst_2 : Module F M] (T : Nakai.EulerSystem F M) {a j r : ℕ} {x : M},
    x ∈ T.piece a j →
      r ≤ Min.min a j → (⇑T.D)^[r + 1] (T.E x) = T.E ((⇑T.D)^[r + 1] x) + ((r + 1) * (T.n + a + j - r)) • (⇑T.D)^[r] x :=
  by exact @Nakai.EulerSystem.iterated_commutator

theorem raise_injective :
  ∀ {F : Type u_1} {M : Type u_2} [_inst : Field F] [_inst_1 : AddCommGroup M]
    [_inst_2 : Module F M] (T : Nakai.EulerSystem F M) [CharZero F] (a j : ℕ), Function.Injective ⇑(T.raiseMap a j) :=
  by exact @Nakai.EulerSystem.raise_injective

theorem split :
  ∀ {F : Type u_1} {M : Type u_2} [_inst : Field F] [_inst_1 : AddCommGroup M]
    [_inst_2 : Module F M] (T : Nakai.EulerSystem F M) [CharZero F] (a j : ℕ) [FiniteDimensional F ↥(T.piece a j)],
    IsCompl (T.raiseMap a j).range (T.lowerMap a j).ker :=
  by exact @Nakai.EulerSystem.split

theorem threshold :
  ∀ {F : Type u_1} {M : Type u_2} [_inst : Field F] [_inst_1 : AddCommGroup M]
    [_inst_2 : Module F M] (T : Nakai.EulerSystem F M) [CharZero F] {m : ℕ},
    T.occurs m → ¬T.occurs 0 → ¬T.occurs 1 → ∃ δ, 2 ≤ δ ∧ δ ≤ m ∧ ∀ (k : ℕ), T.occurs k ↔ δ ≤ k :=
  by exact @Nakai.EulerSystem.threshold

theorem irreducible_square :
  ∀ {k : Type u_1} {G : Type u_2} {V : Type u_3} [_inst : Field k]
    [_inst_1 : AddCommGroup V] [_inst_2 : Module k V] [_inst_3 : Group G] (ρ : Representation k G V) [_inst_4 : Fintype G]
    [ρ.IsIrreducible] [FiniteDimensional k V] [IsAlgClosed k],
    2 ≤ Module.finrank k V → Module.finrank k V ^ 2 ≤ Fintype.card G - 1 :=
  by exact @Nakai.Rigidity.irreducible_square

theorem diagonal_bound :
  ∀ {k : Type u_1} {G : Type u_2} [_inst : Field k] [_inst_1 : Group G]
    [_inst_2 : Fintype G] [IsAlgClosed k] [CharZero k] {r δ : ℕ},
    2 ≤ r →
      2 ≤ δ →
        ∀ (σ : Representation k G (Nakai.Rigidity.Symbols k r (δ - 1))),
          Module.finrank k (σ.IntertwiningMap σ) = 1 →
            (r + δ - 2).choose (r - 1) ^ 2 ≤ Fintype.card G - 1 ∧ δ ≤ (Fintype.card G - 1).sqrt :=
  by exact @Nakai.Rigidity.diagonal_bound

theorem first_diagonal_departure :
  ∀ {k : Type u_1} {G : Type u_2} [_inst : Field k] [_inst_1 : Group G]
    [_inst_2 : Fintype G] [IsAlgClosed k] [CharZero k] {r : ℕ},
    2 ≤ r →
      ∀ (σ : (i : ℕ) → Representation k G (Nakai.Rigidity.Symbols k r i)),
        Module.finrank k ((σ 1).IntertwiningMap (σ 1)) = 1 →
          ∃ d,
            IsLeast {i | 0 < i ∧ Module.finrank k ((σ i).IntertwiningMap (σ i)) ≠ 1} d ∧
              2 ≤ d ∧ (r + d - 2).choose (r - 1) ^ 2 ≤ Fintype.card G - 1 ∧ d ≤ (Fintype.card G - 1).sqrt :=
  by exact @Nakai.Rigidity.first_diagonal_departure

theorem scalar_iff_no_intermediate :
  ∀ {k : Type u_1} {G : Type u_2} {V : Type u_3} [_inst : Field k]
    [_inst_1 : AddCommGroup V] [_inst_2 : Module k V] [_inst_3 : Group G] [_inst_4 : Fintype G] (ρ : Representation k G V),
    Function.Injective ⇑ρ → (Nakai.Rigidity.ScalarAction ρ ↔ Nakai.Rigidity.NoIntermediate ρ) :=
  by exact @Nakai.Rigidity.scalar_iff_no_intermediate

theorem least_invariant_iff_scalar :
  ∀ {k : Type u_1} {G : Type u_2} {V : Type u_3} [_inst : Field k]
    [_inst_1 : AddCommGroup V] [_inst_2 : Module k V] [_inst_3 : Group G] [_inst_4 : Fintype G] (ρ : Representation k G V)
    [Nontrivial V],
    Function.Injective ⇑ρ →
      (IsLeast {d | 0 < d ∧ Nakai.Rigidity.HasInvariant ρ d} (Fintype.card G) ↔ Nakai.Rigidity.ScalarAction ρ) :=
  by exact @Nakai.Rigidity.least_invariant_iff_scalar

theorem moving_rigidity :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] (ρ : Representation k G V) [_inst_4 : Fintype G] [Nontrivial V]
    [FiniteDimensional k V] [CharZero k],
    Function.Injective ⇑ρ →
      (∀ (v : V), (∀ (g : G), (ρ g) v = v) → v = 0) →
        (∃ d,
            IsLeast {j | Nakai.Rigidity.SymbolGap ρ j} d ∧
              2 ≤ d ∧ d ≤ Fintype.card G ∧ (d = Fintype.card G ↔ Nakai.Rigidity.ScalarAction ρ)) ∧
          ∀ (j : ℕ), Fintype.card G ≤ j → Nakai.Rigidity.SymbolGap ρ j :=
  by exact @Nakai.Rigidity.moving_rigidity

theorem scalar_gap_iff :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] (ρ : Representation k G V) [_inst_4 : Fintype G] [Nontrivial V]
    [FiniteDimensional k V],
    Function.Injective ⇑ρ →
      Nakai.Rigidity.ScalarAction ρ → 1 < Fintype.card G → ∀ (j : ℕ), Nakai.Rigidity.SymbolGap ρ j ↔ Fintype.card G ≤ j :=
  by exact @Nakai.Rigidity.scalar_gap_iff

theorem relations_forms :
  ∀ {R : Type u_1} [_inst : CommRing R] (k : ℕ),
    0 < k → ∀ (x y u v : R), Nakai.Dic.relations k (Nakai.Dic.forms k x y u v) :=
  by exact @Nakai.Dic.relations_forms

theorem determinants_forms :
  ∀ {R : Type u_1} [_inst : CommRing R] (k : ℕ),
    0 < k →
      ∀ (x y u v : R),
        have a := Nakai.Dic.forms k x y u v;
        have K := ↑k;
        have U := Nakai.Dic.forms k x y 1 0;
        have V := Nakai.Dic.forms k x y 0 1;
        U.p * V.q - V.p * U.q = a.h ∧
          -2 * a.g * (a.f ^ 2 - 4 * (K + 1) * a.g ^ k) - a.f * (2 * K * a.f * a.g) =
            -2 * (K + 1) * a.g * (a.f ^ 2 - 4 * a.g ^ k) :=
  by exact @Nakai.Dic.determinants_forms

theorem group_normal :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          ∀ (g : Equiv.Perm (ℂ × ℂ)),
            g ∈ Nakai.Dic.group ζ ↔ ∃ i : Fin (2*k), g = Nakai.Dic.sigma (ζ ^ i.val) ∨ g = Nakai.Dic.sigma (ζ ^ i.val) * Nakai.Dic.tau :=
  by exact @Nakai.Dic.group_normal

theorem group_card :
  ∀ (k : ℕ), 0 < k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → Nat.card ↥(Nakai.Dic.group ζ) = 4 * k :=
  by exact @Nakai.Dic.group_card

theorem group_free :
  ∀ (k : ℕ),
    0 < k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → ∀ g ∈ Nakai.Dic.group ζ, ∀ (p : ℂ × ℂ), p ≠ (0, 0) → g p = p → g = 1 :=
  by exact @Nakai.Dic.group_free

theorem noncommuting_generators :
  ∀ (k : ℕ),
    2 ≤ k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → Nakai.Dic.tau * Nakai.Dic.sigma ζ ≠ Nakai.Dic.sigma ζ * Nakai.Dic.tau :=
  by exact @Nakai.Dic.noncommuting_generators

theorem forms_invariant :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          ∀ g ∈ Nakai.Dic.group ζ,
            ∀ (p q : ℂ × ℂ),
              Nakai.Dic.forms k (g p).1 (g p).2 ((Nakai.Dic.dual g) q).1 ((Nakai.Dic.dual g) q).2 =
                Nakai.Dic.forms k p.1 p.2 q.1 q.2 :=
  by exact @Nakai.Dic.forms_invariant

theorem dual_pairing :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          ∀ g ∈ Nakai.Dic.group ζ,
            ∀ (p q : ℂ × ℂ),
              (g p).1 * ((Nakai.Dic.dual g) q).1 + (g p).2 * ((Nakai.Dic.dual g) q).2 = p.1 * q.1 + p.2 * q.2 :=
  by exact @Nakai.Dic.dual_pairing

theorem span_standard_forms :
  ∀ {R : Type u_1} [_inst : CommRing R] [_inst_1 : Algebra ℂ R] (k : ℕ),
    0 < k →
      ∀ (x y u v : R),
        Subalgebra.toSubmodule (Nakai.Dic.generated (Nakai.Dic.forms k x y u v)) =
          Submodule.span ℂ (Nakai.Dic.standard (Nakai.Dic.forms k x y u v)) :=
  by exact @Nakai.Dic.span_standard_forms

theorem scalar_pairs :
  ∀ {R : Type u_1} [_inst : CommRing R] [_inst_1 : Algebra ℂ R] (k a b : ℕ),
    a ≡ b [MOD 2 * k] →
      ∀ (x y : R),
        x ^ a * y ^ b + y ^ a * (-x) ^ b ∈ Submodule.span ↥(Nakai.Dic.base k x y) {1, x * y * (x ^ (2 * k) - y ^ (2 * k))} :=
  by exact @Nakai.Dic.scalar_pairs

theorem field_pairs :
  ∀ {R : Type u_1} [_inst : CommRing R] [_inst_1 : Algebra ℂ R] (k : ℕ),
    0 < k →
      ∀ (a b : ℕ),
        a ≡ b + 1 [MOD 2 * k] →
          ∀ (x y u v : R),
            have t := Nakai.Dic.forms k x y u v;
            x ^ a * y ^ b * u + y ^ a * (-x) ^ b * v ∈ Submodule.span ↥(Nakai.Dic.base k x y) {t.e, t.p, t.q, t.z} :=
  by exact @Nakai.Dic.field_pairs

theorem eliminate :
  ∀ {R : Type u_1} [_inst : CommRing R] (s t a b : R),
    Nakai.Series.gapNum s t a b = Nakai.Series.cancelled s t a * Nakai.Series.reducedNum s t a b :=
  by exact @Nakai.Series.eliminate

theorem specialize_num :
  ∀ {R : Type u_1} [_inst : CommRing R] (t b : R),
    Nakai.Series.reducedNum 1 t 1 b = Nakai.Series.baseNum t * ((1 - t) * (1 - b)) - t * b * ((1 - t) ^ 2 * (1 + t ^ 2)) :=
  by exact @Nakai.Series.specialize_num

theorem specialize_den :
  ∀ {R : Type u_1} [_inst : CommRing R] (t b : R),
    Nakai.Series.reducedDen 1 t 1 b = Nakai.Series.baseDen t * ((1 - t) * (1 - b)) :=
  by exact @Nakai.Series.specialize_den

theorem specialize_corr :
  ∀ {R : Type u_1} [_inst : CommRing R] (t b : R),
    Nakai.Series.reducedDen 1 t 1 b = Nakai.Series.corrDen t b * ((1 - t) ^ 2 * (1 + t ^ 2)) :=
  by exact @Nakai.Series.specialize_corr

theorem rational_eq :
  ∀ {k : ℕ},
    0 < k →
      Nakai.Series.series k * Nakai.Series.reducedDen 1 PowerSeries.X 1 (PowerSeries.X ^ (2 * k)) =
        Nakai.Series.reducedNum 1 PowerSeries.X 1 (PowerSeries.X ^ (2 * k)) :=
  by exact @Nakai.Series.rational_eq

theorem rational_unique :
  ∀ {k : ℕ},
    0 < k →
      ∀ (f : PowerSeries ℚ),
        f * Nakai.Series.reducedDen 1 PowerSeries.X 1 (PowerSeries.X ^ (2 * k)) =
            Nakai.Series.reducedNum 1 PowerSeries.X 1 (PowerSeries.X ^ (2 * k)) ↔
          f = Nakai.Series.series k :=
  by exact @Nakai.Series.rational_unique

theorem specialize :
  ∀ {R : Type u_1} [_inst : CommRing R] [IsDomain R] {k : ℕ},
    0 < k →
      ∀ (s t Q : R) (φ : R →+* PowerSeries ℚ),
        φ s = 1 →
          φ t = PowerSeries.X →
            Nakai.Series.cancelled s t (s ^ (2 * k)) ≠ 0 →
              Q * (Nakai.Series.cancelled s t (s ^ (2 * k)) * Nakai.Series.reducedDen s t (s ^ (2 * k)) (t ^ (2 * k))) =
                  Nakai.Series.gapNum s t (s ^ (2 * k)) (t ^ (2 * k)) →
                φ Q = Nakai.Series.series k :=
  by exact @Nakai.Series.specialize

theorem first_difference :
  ∀ {k l : ℕ},
    2 ≤ k →
      k < l →
        (∀ j ≤ 2 * k, Nakai.Series.lengthCoeff k j = Nakai.Series.lengthCoeff l j) ∧
          Nakai.Series.lengthCoeff l (2 * k + 1) - Nakai.Series.lengthCoeff k (2 * k + 1) = 1 :=
  by exact @Nakai.Series.first_difference

theorem residue_formula :
  ∀ {d : ℕ},
    0 < d →
      ∀ (c : ℕ) (F P : PowerSeries ℚ),
        F * (1 - PowerSeries.X ^ d) ^ (c + 1) = P →
          ∀ (n : ℕ),
            (PowerSeries.coeff n) F =
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
                (PowerSeries.coeff p.1) P * if d ∣ p.2 then ↑((c + p.2 / d).choose c) else 0 :=
  by exact @Nakai.Series.residue_formula

theorem seed_eq :
  ∀ {k : ℕ},
    2 ≤ k → Nakai.Series.series k * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 4)) = Nakai.Series.seed k :=
  by exact @Nakai.Series.seed_eq

theorem onset :
  ∀ {k : ℕ},
    2 ≤ k →
      Nakai.Series.lengthCoeff k 0 = 0 ∧
        Nakai.Series.lengthCoeff k 1 = 0 ∧ Nakai.Series.lengthCoeff k 2 = 3 ∧ ∀ j ≥ 2, 0 < Nakai.Series.lengthCoeff k j :=
  by exact @Nakai.Series.onset

theorem uniform_den :
  ∀ {k L : ℕ},
    2 ≤ k →
      4 ∣ L → 2 * k ∣ L → Nakai.Series.series k * (1 - PowerSeries.X ^ L) ^ 4 = Nakai.Series.numerator PowerSeries.X k L :=
  by exact @Nakai.Series.uniform_den

theorem numerator_degree :
  ∀ {k L : ℕ},
    0 < L → 4 ∣ L → 2 * k ∣ L → (Nakai.Series.numerator (Polynomial.X : ℚ[X]) k L).natDegree < 4 * L :=
  by exact @Nakai.Series.numerator_degree

theorem third_difference :
  ∀ {k L : ℕ},
    2 ≤ k →
      0 < L →
        4 ∣ L →
          2 * k ∣ L →
            ∀ (j : ℕ),
              Nakai.Series.lengthCoeff k (j + 3 * L) - 3 * Nakai.Series.lengthCoeff k (j + 2 * L) +
                    3 * Nakai.Series.lengthCoeff k (j + L) -
                  Nakai.Series.lengthCoeff k j =
                6 * Nakai.Series.leading k * ↑L ^ 3 :=
  by exact @Nakai.Series.third_difference

theorem cubic :
  ∀ {k : ℕ},
    2 ≤ k →
      ∀ (r : ℕ),
        have L := Nat.lcm 4 (2 * k);
        ∃ b c d,
          ∀ (n : ℕ),
            Nakai.Series.lengthCoeff k (r + n * L) = Nakai.Series.leading k * ↑L ^ 3 * ↑n ^ 3 + b * ↑n ^ 2 + c * ↑n + d :=
  by exact @Nakai.Series.cubic

theorem realized_iff :
  ∀ {K : Type u_1} {G : Type u_2} {V : Type u_3} [_inst : Field K] [_inst_1 : Group G]
    [_inst_2 : AddCommGroup V] [_inst_3 : Module K V] (ρ : Representation K G V) [Finite G] [Infinite K] (L : Subgroup G),
    (∃ x, Nakai.Action.stabilizer ρ x = L) ↔ Nakai.Action.pointwise ρ (Nakai.Action.commonFixed ρ L) = L :=
  by exact @Nakai.Action.realized_iff

theorem residual_trivial_iff :
  ∀ {K : Type u_1} {G : Type u_2} {V : Type u_3} [_inst : Field K] [_inst_1 : Group G]
    [_inst_2 : AddCommGroup V] [_inst_3 : Module K V] (ρ : Representation K G V),
    Subsingleton (G ⧸ Nakai.Action.reflections ρ) ↔ Nakai.Action.reflections ρ = ⊤ :=
  by exact @Nakai.Action.residual_trivial_iff

theorem residual_faithful :
  ∀ {K : Type u_1} {G : Type u_2} {V : Type u_3} {W : Type u_4} [_inst : Field K]
    [_inst_1 : Group G] [_inst_2 : AddCommGroup V] [_inst_3 : Module K V] [_inst_4 : AddCommGroup W] [_inst_5 : Module K W]
    (ρ : Representation K G V) (N : Subgroup G) [_inst_6 : N.Normal] (σ : Representation K (G ⧸ N) W) (π : V → W),
    (∀ (g : G) (x : V), π ((ρ g) x) = (σ ((QuotientGroup.mk' N) g)) (π x)) →
      (∀ (x y : V), π x = π y → ∃ n ∈ N, (ρ n) x = y) →
        ∀ [Finite G] [Infinite K], Function.Injective ⇑ρ → Function.Injective ⇑σ :=
  by exact @Nakai.Action.residual_faithful

theorem lift_reflection :
  ∀ {K : Type u_1} {G : Type u_2} {V : Type u_3} {W : Type u_4} [_inst : Field K]
    [_inst_1 : Group G] [_inst_2 : AddCommGroup V] [_inst_3 : Module K V] [_inst_4 : AddCommGroup W] [_inst_5 : Module K W]
    (ρ : Representation K G V) (N : Subgroup G) [_inst_6 : N.Normal] (σ : Representation K (G ⧸ N) W) (π : V → W),
    (∀ (g : G) (x : V), π ((ρ g) x) = (σ ((QuotientGroup.mk' N) g)) (π x)) →
      (∀ (x y : V), π x = π y → ∃ n ∈ N, (ρ n) x = y) →
        ∀ [IsAlgClosed K] [Finite G] [Infinite K] [FiniteDimensional K V] [FiniteDimensional K W],
          Function.Injective ⇑ρ →
            (∀ (ℓ : Module.Dual K W), Nakai.Action.PolynomialOnLines (⇑ℓ ∘ π)) →
              ∀ (h : G ⧸ N),
                Nakai.Action.movedRank σ h = 1 → ∃ g, (QuotientGroup.mk' N) g = h ∧ Nakai.Action.movedRank ρ g = 1 :=
  by exact @Nakai.Action.lift_reflection

theorem orbit_separator :
  ∀ {K : Type u_1} {G : Type u_2} {V : Type u_3} [_inst : Field K] [_inst_1 : Group G]
    [_inst_2 : AddCommGroup V] [_inst_3 : Module K V] (ρ : Representation K G V) [Finite G] [Infinite K] (L : Subgroup G)
    (x y : V),
    (¬∃ n ∈ L, (ρ n) x = y) →
      ∃ f ∈ Nakai.Action.polyFunctions K V, (∀ n ∈ L, ∀ (z : V), f ((ρ n) z) = f z) ∧ f x ≠ 0 ∧ f y = 0 :=
  by exact @Nakai.Action.orbit_separator

theorem remove_reflections :
  ∀ {K : Type u_1} {G : Type u_2} {V : Type u_3} {W : Type u_4} [_inst : Field K]
    [_inst_1 : Group G] [_inst_2 : AddCommGroup V] [_inst_3 : Module K V] [_inst_4 : AddCommGroup W] [_inst_5 : Module K W]
    (ρ : Representation K G V) [IsAlgClosed K] [Finite G] [Infinite K] [FiniteDimensional K V] [FiniteDimensional K W],
    Function.Injective ⇑ρ →
      ∀ (τ : Representation K (G ⧸ Nakai.Action.reflections ρ) W) (p : V → W),
        (∀ (g : G) (x : V), p ((ρ g) x) = (τ ((QuotientGroup.mk' (Nakai.Action.reflections ρ)) g)) (p x)) →
          (∀ (ℓ : Module.Dual K W), ⇑ℓ ∘ p ∈ Nakai.Action.polyFunctions K V) →
            Nakai.Action.coordinatesGenerate ρ (Nakai.Action.reflections ρ) p →
              Function.Injective ⇑τ ∧ ∀ (h : G ⧸ Nakai.Action.reflections ρ), h ≠ 1 → 2 ≤ Nakai.Action.movedRank τ h :=
  by exact @Nakai.Action.remove_reflections

theorem invariant_scalars_iff :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          ∀ (r : Nakai.Dic.Observable),
            r ∈ Nakai.Dic.scalars ∧ Nakai.Dic.invariant ζ r ↔
              r ∈
                Submodule.span ↥(Nakai.Dic.base k Nakai.Dic.X Nakai.Dic.Y)
                  {1, Nakai.Dic.X * Nakai.Dic.Y * (Nakai.Dic.X ^ (2 * k) - Nakai.Dic.Y ^ (2 * k))} :=
  by exact @Nakai.Dic.invariant_scalars_iff

theorem invariant_symbols_iff :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          ∀ (r : Nakai.Dic.Observable),
            have t := Nakai.Dic.forms k Nakai.Dic.X Nakai.Dic.Y Nakai.Dic.U Nakai.Dic.V;
            r ∈ Nakai.Dic.symbols ∧ Nakai.Dic.invariant ζ r ↔
              r ∈ Submodule.span ↥(Nakai.Dic.base k Nakai.Dic.X Nakai.Dic.Y) {t.e, t.p, t.q, t.z} :=
  by exact @Nakai.Dic.invariant_symbols_iff

theorem symbolAlgebra_eq_generated :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          Nakai.Dic.symbolAlgebra ζ =
            Nakai.Dic.generated (Nakai.Dic.forms k Nakai.Dic.X Nakai.Dic.Y Nakai.Dic.U Nakai.Dic.V) :=
  by exact @Nakai.Dic.symbolAlgebra_eq_generated

theorem symbolAlgebra_span :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          Subalgebra.toSubmodule (Nakai.Dic.symbolAlgebra ζ) =
            Submodule.span ℂ (Nakai.Dic.standard (Nakai.Dic.forms k Nakai.Dic.X Nakai.Dic.Y Nakai.Dic.U Nakai.Dic.V)) :=
  by exact @Nakai.Dic.symbolAlgebra_span

theorem scalar_components :
  ∀ (k : ℕ),
    0 < k →
      ∀ (ζ : ℂˣ),
        orderOf ζ = 2 * k →
          ∀ r ∈ Nakai.Dic.scalars,
            Nakai.Dic.invariant ζ r →
              ∃! A : Nakai.Dic.base k Nakai.Dic.X Nakai.Dic.Y, ∃ B : Nakai.Dic.base k Nakai.Dic.X Nakai.Dic.Y, r = A.val + Nakai.Dic.X * Nakai.Dic.Y * (Nakai.Dic.X ^ (2 * k) - Nakai.Dic.Y ^ (2 * k)) * B.val :=
  by exact @Nakai.Dic.scalar_components

theorem minimal_step :
  ∀ {k : ℕ},
    2 ≤ k → Nakai.Series.Step k (Nat.lcm 4 (2 * k)) ∧ ∀ (L : ℕ), Nakai.Series.Step k L → Nat.lcm 4 (2 * k) ∣ L :=
  by exact @Nakai.Series.minimal_step

theorem quaternion :
  Nakai.Series.series 2 * Nakai.Series.quatDen PowerSeries.X =
    Nakai.Series.quatNum PowerSeries.X :=
  by exact @Nakai.Series.quaternion

theorem least_cubic_step :
  ∀ {k : ℕ}, 2 ≤ k → IsLeast {L | 0 < L ∧ Nakai.Series.CubicStep k L} (Nat.lcm 4 (2 * k)) :=
  by exact @Nakai.Series.least_cubic_step

theorem cancel_nonzero :
  ∀ {k : ℕ},
    2 ≤ k → Nakai.Series.cancelled Nakai.Series.s Nakai.Series.t (Nakai.Series.s ^ (2 * k)) ≠ 0 :=
  by exact @Nakai.Series.cancel_nonzero

theorem hilbert_specialization :
  ∀ {k : ℕ},
    2 ≤ k →
      ∀ (Q : Nakai.Series.BiSeries),
        Nakai.Series.HilbertIdentity k Q → (PowerSeries.map (Polynomial.evalRingHom 1)) Q = Nakai.Series.series k :=
  by exact @Nakai.Series.hilbert_specialization

theorem all_lengths :
  ∀ {k : ℕ},
    2 ≤ k →
      ∀ (Q : Nakai.Series.BiSeries),
        Nakai.Series.HilbertIdentity k Q →
          ∀ (j : ℕ), Polynomial.eval 1 ((PowerSeries.coeff j) Q) = Nakai.Series.lengthCoeff k j :=
  by exact @Nakai.Series.all_lengths

theorem separate :
  ∀ {k l : ℕ},
    2 ≤ k →
      k < l →
        ∀ (Q R : Nakai.Series.BiSeries),
          Nakai.Series.HilbertIdentity k Q →
            Nakai.Series.HilbertIdentity l R →
              (∀ j ≤ 2 * k, Polynomial.eval 1 ((PowerSeries.coeff j) Q) = Polynomial.eval 1 ((PowerSeries.coeff j) R)) ∧
                Polynomial.eval 1 ((PowerSeries.coeff (2 * k + 1)) R) -
                    Polynomial.eval 1 ((PowerSeries.coeff (2 * k + 1)) Q) =
                  1 :=
  by exact @Nakai.Series.separate

theorem generated_diagonal :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] (ρ : Representation k G V) [Fintype G] [CharZero k]
    [FiniteDimensional k V] [IsAlgClosed k] [ρ.IsIrreducible],
    2 ≤ Module.finrank k V →
      ∀ {a j : ℕ} {F : Module.Dual k V → V → k},
        Nakai.Rigidity.Generated ρ a j F → a = j → ∃ c, ∀ (x : Module.Dual k V) (y : V), F x y = c * x y ^ j :=
  by exact @Nakai.Rigidity.generated_diagonal

theorem no_gap_irreducible :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] (ρ : Representation k G V) [Fintype G] [CharZero k]
    [FiniteDimensional k V] [IsAlgClosed k] [ρ.IsIrreducible],
    2 ≤ Module.finrank k V → ∀ {j : ℕ}, ¬Nakai.Rigidity.SymbolGap ρ j → (Nakai.Rigidity.powerAction ρ j).IsIrreducible :=
  by exact @Nakai.Rigidity.no_gap_irreducible

theorem powers_choose :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] [CharZero k] [FiniteDimensional k V] (r j : ℕ),
    Module.finrank k V = r + 1 → (r + j).choose r ≤ Module.finrank k ↥(Nakai.Rigidity.powers k V j) :=
  by exact @Nakai.Rigidity.powers_choose

theorem gap_free_bound :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] (ρ : Representation k G V) [_inst_4 : Fintype G] [CharZero k]
    [FiniteDimensional k V] [IsAlgClosed k] [ρ.IsIrreducible],
    2 ≤ Module.finrank k V →
      ∀ {δ : ℕ},
        2 ≤ δ →
          ¬Nakai.Rigidity.SymbolGap ρ (δ - 1) →
            (Module.finrank k V + δ - 2).choose (Module.finrank k V - 1) ^ 2 ≤ Fintype.card G - 1 ∧
              δ ≤ (Fintype.card G - 1).sqrt :=
  by exact @Nakai.Rigidity.gap_free_bound

theorem irreducible_first_gap :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] (ρ : Representation k G V) [_inst_4 : Fintype G] [CharZero k]
    [FiniteDimensional k V] [IsAlgClosed k] [ρ.IsIrreducible],
    2 ≤ Module.finrank k V →
      Function.Injective ⇑ρ →
        ∃ δ,
          IsLeast {j | Nakai.Rigidity.SymbolGap ρ j} δ ∧
            2 ≤ δ ∧
              (Module.finrank k V + δ - 2).choose (Module.finrank k V - 1) ^ 2 ≤ Fintype.card G - 1 ∧
                δ ≤ (Fintype.card G - 1).sqrt :=
  by exact @Nakai.Rigidity.irreducible_first_gap

theorem summand_gap :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] {ρ : Representation k G V} {W : Type u_4}
    [_inst_4 : AddCommGroup W] [_inst_5 : Module k W] {σ : Representation k G W} (i : σ.IntertwiningMap ρ)
    (p : ρ.IntertwiningMap σ),
    (∀ (w : W), p (i w) = w) → ∀ {j : ℕ}, Nakai.Rigidity.SymbolGap σ j → Nakai.Rigidity.SymbolGap ρ j :=
  by exact @Nakai.Rigidity.summand_gap

theorem summand_first_gap :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] {ρ : Representation k G V} {W : Type u_4}
    [_inst_4 : AddCommGroup W] [_inst_5 : Module k W] {σ : Representation k G W} [_inst_6 : Fintype G] [CharZero k]
    [FiniteDimensional k W] [IsAlgClosed k] [σ.IsIrreducible],
    2 ≤ Module.finrank k W →
      ∀ (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap σ),
        (∀ (w : W), p (i w) = w) →
          ∀ {δ : ℕ},
            IsLeast {j | Nakai.Rigidity.SymbolGap ρ j} δ →
              (Module.finrank k W + δ - 2).choose (Module.finrank k W - 1) ^ 2 ≤ Fintype.card G - 1 ∧
                δ ≤ (Fintype.card G - 1).sqrt :=
  by exact @Nakai.Rigidity.summand_first_gap

theorem constituent_bound :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] {ρ : Representation k G V} {W : Type u_4}
    [_inst_4 : AddCommGroup W] [_inst_5 : Module k W] {σ : Representation k G W} [_inst_6 : Fintype G] [CharZero k]
    [FiniteDimensional k W] [IsAlgClosed k] [σ.IsIrreducible],
    2 ≤ Module.finrank k W →
      ∀ (i : σ.IntertwiningMap ρ),
        Function.Injective ⇑i →
          ∀ {δ : ℕ},
            IsLeast {j | Nakai.Rigidity.SymbolGap ρ j} δ →
              (Module.finrank k W + δ - 2).choose (Module.finrank k W - 1) ^ 2 ≤ Fintype.card G - 1 ∧
                δ ≤ (Fintype.card G - 1).sqrt :=
  by exact @Nakai.Rigidity.constituent_bound

theorem first_gap_bounds :
  ∀ {k : Type u_1} {V : Type u_2} [_inst : Field k] [_inst_1 : AddCommGroup V]
    [_inst_2 : Module k V] {G : Type u_3} [_inst_3 : Group G] {ρ : Representation k G V} {W : Type u_4}
    [_inst_4 : AddCommGroup W] [_inst_5 : Module k W] {σ : Representation k G W} [_inst_6 : Fintype G] [CharZero k]
    [Nontrivial V] [FiniteDimensional k W] [IsAlgClosed k] [σ.IsIrreducible],
    Function.Injective ⇑ρ →
      (∀ (v : V), (∀ (g : G), (ρ g) v = v) → v = 0) →
        2 ≤ Module.finrank k W →
          ∀ (i : σ.IntertwiningMap ρ),
            Function.Injective ⇑i →
              ∃ δ,
                IsLeast {j | Nakai.Rigidity.SymbolGap ρ j} δ ∧
                  2 ≤ δ ∧
                    δ ≤ Fintype.card G ∧
                      (δ = Fintype.card G ↔ Nakai.Rigidity.ScalarAction ρ) ∧
                        (Module.finrank k W + δ - 2).choose (Module.finrank k W - 1) ^ 2 ≤ Fintype.card G - 1 ∧
                          δ ≤ (Fintype.card G - 1).sqrt :=
  by exact @Nakai.Rigidity.first_gap_bounds

theorem deriv_word_symbol :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R] [_inst_2 : Algebra K R] (l : List (Derivation K R R)) (r : R), Nakai.topSymbol
    (Nakai.derivWord l) (List.replicate l.length r) = ↑l.length.factorial * (List.map (fun d => d r) l).prod :=
  by exact @Nakai.deriv_word_symbol

theorem diagonal_kernel :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R] [_inst_2 : Algebra K R] [IsDomain R] [CharZero R] {P : Module.End K R} {i : ℕ},
    P ∈ Nakai.diffOrder K R i → ((∀ (r : R), Nakai.topSymbol P (List.replicate i r) = 0) ↔ P ∈ Nakai.lowerOrder K R i) :=
  by exact @Nakai.diagonal_kernel

theorem cancellation :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R] [_inst_2 : Algebra K R] {A : Type u_3} [_inst_3 : CommRing A] [_inst_4 :
    Algebra R A] [_inst_5 : Algebra K A] (N : Nakai.NormalOrder K R A) [IsDomain R] [CharZero R] (ev : R → A →ₐ[R] R), (∀ (r : R) (d : Derivation K R R), (ev
    r) (N.field d) = d r) → (∀ (a : A), (∀ (r : R), (ev r) a = 0) → a = 0) → ∀ (j : ℕ), Nakai.generatedSpace K R ⊓ Nakai.diffOrder K R j = N.bounded j :=
  by exact @Nakai.NormalOrder.cancellation

theorem gradient_quotient :
  ∀ {K : Type u_1} {R : Type u_2} [_inst : CommRing K] [_inst_1 : CommRing R] [_inst_2 : Algebra K R] {A : Type u_3} [_inst_3 : CommRing A] [_inst_4 :
    Algebra R A] [_inst_5 : Algebra K A] (N : Nakai.NormalOrder K R A) [IsDomain R] [CharZero R] (ev : R → A →ₐ[R] R), (∀ (r : R) (d : Derivation K R R), (ev
    r) (N.field d) = d r) → (∀ (a : A), (∀ (r : R), (ev r) a = 0) → a = 0) → ∀ (j : ℕ) (U : Submodule R A), (∀ a ∈ U, N.op a ∈ Nakai.diffOrder K R j) →
    N.products j ≤ U → (∀ a ∈ U, ∀ (r : R), Nakai.topSymbol (N.op a) (List.replicate j r) = ↑j.factorial * (ev r) a) → (∀ P ∈ Nakai.diffOrder K R j, ∃ a ∈ U,
    ∀ (r : R), Nakai.topSymbol P (List.replicate j r) = ↑j.factorial * (ev r) a) → Nonempty (Nakai.Obstruction K R j ≃ₗ[R] Nakai.subQuot U (N.products j)) :=
  by exact @Nakai.NormalOrder.gradient_quotient

theorem polynomial_generated :
  ∀ (F : Type u_1) (σ : Type u_2) [_inst : Field F] [CharZero F] [Fintype σ], Nakai.IsDiffOpsGeneratedByDerivations F (MvPolynomial σ F) :=
  by exact @Nakai.polynomial_generated

theorem polynomial_obstruction :
  ∀ (F : Type u_1) (σ : Type u_2) [_inst : Field F] [CharZero F] [Fintype σ] (j : ℕ), Subsingleton (Nakai.Obstruction F (MvPolynomial σ F) j) :=
  by exact @Nakai.polynomial_obstruction

theorem evalGradient_injective :
  ∀ (F : Type u_1) (σ : Type u_2) [_inst : Field F] [CharZero F] [Fintype σ], Function.Injective ⇑(Nakai.evalGradient F σ) :=
  by exact @Nakai.evalGradient_injective

theorem polynomial_symbols :
  ∀ (F : Type u_1) (σ : Type u_2) [_inst : Field F] [CharZero F] [Fintype σ] (j : ℕ), Nonempty (Nakai.subQuot (Nakai.diffOrder F (MvPolynomial σ F) j)
    (Nakai.lowerOrder F (MvPolynomial σ F) j) ≃ₗ[MvPolynomial σ F] ↥(MvPolynomial.homogeneousSubmodule σ (MvPolynomial σ F) j)) :=
  by exact @Nakai.polynomial_symbols

theorem fixed_derivation_zero :
  ∀ {K : Type u_1} {S : Type u_2} {G : Type u_3} [_inst : CommRing K] [_inst_1 : CommRing S] [IsDomain S] [_inst_3 : Algebra K S] [_inst_4 : Group G]
    [Fintype G] (ρ : G →* S →ₐ[K] S) (D : Derivation K S S), (∀ (a : S), (∀ (g : G), (ρ g) a = a) → D a = 0) → D = 0 :=
  by exact @Nakai.fixed_derivation_zero

theorem invariant_class_lift :
  ∀ {K : Type u_1} {S : Type u_2} {G : Type u_3} [_inst : CommRing S] [_inst_1 : Group G] [_inst_2 : Field K] [CharZero K] [_inst_4 : Algebra K S] [Fintype
    G] (ρ : G →* S →ₐ[K] S) {P : Module.End K S} {j : ℕ}, P ∈ Nakai.diffOrder K S j → (∀ (g : G), (Nakai.conjugateOp ρ g) P - P ∈ Nakai.lowerOrder K S j) → ∃
    Q ∈ Nakai.diffOrder K S j, Q - P ∈ Nakai.lowerOrder K S j ∧ ∀ (g : G) (a : S), Q ((ρ g) a) = (ρ g) (Q a) :=
  by exact @Nakai.invariant_class_lift

theorem stabilizer_fiber_dim :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A] {U : Nakai.Pieces F A} {G : Type u_3} [_inst_3 : Group G]
    (L : Nakai.LocalAction U G) [Fintype G] [CharZero F] (j : ℕ) [FiniteDimensional F (L.atPoint.coinvariantPiece j)], Module.finrank F
    (L.fixed.reducedDefect L.coeff j) = Module.finrank F (L.atPoint.coinvariantPiece j) - Module.finrank F ↥(L.atPoint.coinvariantProducts j) :=
  by exact @Nakai.LocalAction.stabilizer_fiber_dim

theorem surjective_onFixed :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A] {U : Nakai.Pieces F A} {G : Type u_3} [_inst_3 : Group G]
    (L : Nakai.LocalAction U G) [Fintype G] [CharZero F] (j : ℕ), Function.Surjective ⇑(L.onFixed j) :=
  by exact @Nakai.LocalAction.surjective_onFixed

theorem productClass_eq :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A] {U : Nakai.Pieces F A} {G : Type u_3} [_inst_3 : Group G]
    (L : Nakai.LocalAction U G) {j : ℕ} {l w : List ↥(U.part 1)} (hl : l.length = j) (hw : w.length = j), List.map (⇑(L.reducePiece 1)) l = List.map
    (⇑(L.reducePiece 1)) w → L.productClass j l hl = L.productClass j w hw :=
  by exact @Nakai.LocalAction.productClass_eq

theorem image_classProducts :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A] {U : Nakai.Pieces F A} {G : Type u_3} [_inst_3 : Group G]
    (L : Nakai.LocalAction U G) [Fintype G] [CharZero F] (j : ℕ), Submodule.map (L.onFixed j) (L.fixed.productSpace j) = L.classProducts j :=
  by exact @Nakai.LocalAction.image_classProducts

theorem coinvariant_fiber_dim :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A] {U : Nakai.Pieces F A} {G : Type u_3} [_inst_3 : Group G]
    (L : Nakai.LocalAction U G) [Fintype G] [CharZero F] (j : ℕ) [FiniteDimensional F ↥(L.atPoint.fixedClasses j)], Module.finrank F (L.fixed.reducedDefect
    L.coeff j) = Module.finrank F ↥(L.atPoint.fixedClasses j) - Module.finrank F ↥(L.atPoint.classProducts j) :=
  by exact @Nakai.LocalAction.coinvariant_fiber_dim

theorem quadMon_linearIndependent :
  LinearIndependent ℂ Nakai.Dic.quadMon :=
  by exact @Nakai.Dic.quadMon_linearIndependent

theorem standard_independent :
  ∀ (k : ℕ), 0 < k → LinearIndependent ℂ (Nakai.Dic.standardValue k) :=
  by exact @Nakai.Dic.standard_independent

theorem standard_finrank :
  ∀ (k : ℕ), 0 < k → ∀ (s : Finset Nakai.Dic.StandardWord), Module.finrank ℂ ↥(Submodule.span ℂ (Nakai.Dic.standardValue k '' ↑s)) = s.card :=
  by exact @Nakai.Dic.standard_finrank

theorem standard_slice :
  ∀ (k : ℕ), 0 < k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → ∀ (i j : ℕ), Module.finrank ℂ ↥(Subalgebra.toSubmodule (Nakai.Dic.symbolAlgebra ζ) ⊓
    Nakai.Dic.homogeneous i j) = Nat.card { w // Nakai.Dic.standardDeg k w = (i, j) } :=
  by exact @Nakai.Dic.standard_slice

theorem orderSymbols_iff :
  ∀ (ζ : ℂˣ) (j : ℕ) (f : Nakai.Dic.Observable), f ∈ Nakai.Dic.orderSymbols ζ j ↔ f ∈ Nakai.Dic.covectorDegree j ∧ Nakai.Dic.invariant ζ f :=
  by exact @Nakai.Dic.orderSymbols_iff

theorem invariant_trace :
  ∀ (k : ℕ), 0 < k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → ∀ (i j : ℕ), 2 * Module.finrank ℂ ↥(Nakai.Dic.invariantPart ζ i j) + Nat.card { a : ℕ × ℕ // (2 * a.1, 2
    * a.2) = (i, j) ∧ (a.1 + a.2) % 2 = 1 } = Nat.card { w // Nakai.Dic.quadDeg w = (i, j) ∧ Nakai.Dic.balanced k w } + Nat.card { a : ℕ × ℕ // (2 * a.1, 2 *
    a.2) = (i, j) ∧ (a.1 + a.2) % 2 = 0 } :=
  by exact @Nakai.Dic.invariant_trace

theorem standardCount :
  ∀ (k : ℕ), 2 ≤ k → Nakai.Count.H (Nakai.Dic.standardDeg k) * ((1 - Nakai.Count.x ^ (2 * k)) * (1 - Nakai.Count.x ^ 4) * (1 - Nakai.Count.x ^ (2 * k - 1) *
    Nakai.Count.y) * (1 - Nakai.Count.x ^ 3 * Nakai.Count.y) * (1 - Nakai.Count.x * Nakai.Count.y)) = Nakai.Series.normalNum Nakai.Count.x Nakai.Count.y
    (Nakai.Count.x ^ (2 * k)) :=
  by exact @Nakai.Count.standardCount

theorem L_identity :
  ∀ {d : ℕ}, 0 < d → ∀ (v w : Nakai.Count.Deg), 0 < v.1 + v.2 → 0 < w.1 + w.2 → Nakai.Count.L d v w * ((1 - Nakai.Count.weight v * Nakai.Count.weight w) * (1
    - Nakai.Count.weight v ^ d) * (1 - Nakai.Count.weight w ^ d)) = 1 - (Nakai.Count.weight v * Nakai.Count.weight w) ^ d :=
  by exact @Nakai.Count.L_identity

theorem diagonal_sum :
  ∀ (k : ℕ), (Nakai.Count.x - Nakai.Count.y) ^ 2 * Nakai.Count.diagonalCount k = Nakai.Count.x ^ 2 * Nakai.Count.L (2 * k) Nakai.Count.ex Nakai.Count.ex - 2
    * Nakai.Count.x * Nakai.Count.y * Nakai.Count.L (2 * k) Nakai.Count.ex Nakai.Count.ey + Nakai.Count.y ^ 2 * Nakai.Count.L (2 * k) Nakai.Count.ey
    Nakai.Count.ey :=
  by exact @Nakai.Count.diagonal_sum

theorem anti_trace :
  ∀ (k : ℕ), 0 < k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → (2 * Nakai.Count.invSeries ζ - Nakai.Count.diagonalCount k) * ((1 + Nakai.Count.x ^ 2) * (1 +
    Nakai.Count.y ^ 2)) = 1 :=
  by exact @Nakai.Count.anti_trace

theorem polynomial_identity :
  ∀ {k : ℕ}, 2 ≤ k → Nakai.Series.HilbertIdentity k (Nakai.Series.polynomialGap k) :=
  by exact @Nakai.Series.polynomial_identity

theorem unique_hilbert :
  ∀ {k : ℕ}, 2 ≤ k → ∀ (Q : Nakai.Series.BiSeries), Nakai.Series.HilbertIdentity k Q ↔ Q = Nakai.Series.polynomialGap k :=
  by exact @Nakai.Series.unique_hilbert

theorem symbol_bidegrees :
  ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → ∀ (i j : ℕ), ((PowerSeries.coeff j) (Nakai.Series.polynomialGap k)).coeff i = ↑(Module.finrank ℂ
    ↥(Nakai.Dic.invariantPart ζ i j)) - ↑(Module.finrank ℂ ↥(Subalgebra.toSubmodule (Nakai.Dic.symbolAlgebra ζ) ⊓ Nakai.Dic.homogeneous i j)) :=
  by exact @Nakai.Count.symbol_bidegrees

theorem symbolHilbert_coeff :
  ∀ (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2 * k) (i j : ℕ), ((PowerSeries.coeff j) (Nakai.Count.symbolHilbert k hk ζ hζ)).coeff i =
    ↑(Module.finrank ℂ ↥(Nakai.Dic.block ζ j i)) :=
  by exact @Nakai.Count.symbolHilbert_coeff

theorem symbol_identity :
  ∀ (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2 * k), Nakai.Series.HilbertIdentity k (Nakai.Count.symbolHilbert k hk ζ hζ) :=
  by exact @Nakai.Count.symbol_identity

theorem symbol_length :
  ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → ∀ (j : ℕ), FiniteDimensional ℂ (Nakai.Dic.SymbolQuotient ζ j) ∧ ↑(Module.finrank ℂ
    (Nakai.Dic.SymbolQuotient ζ j)) = Nakai.Series.lengthCoeff k j :=
  by exact @Nakai.Count.symbol_length

theorem symbol_rational :
  ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → (PowerSeries.mk fun j => (Module.finrank ℂ (Nakai.Dic.SymbolQuotient ζ j) : ℚ)) = Nakai.Series.base -
    PowerSeries.X ^ (2 * k + 1) * Nakai.Series.kernelSeries k :=
  by exact @Nakai.Count.symbol_rational

theorem symbol_first_difference :
  ∀ (k l : ℕ), 2 ≤ k → k < l → ∀ (ζ η : ℂˣ), orderOf ζ = 2 * k → orderOf η = 2 * l → (∀ j ≤ 2 * k, Module.finrank ℂ (Nakai.Dic.SymbolQuotient ζ j) =
    Module.finrank ℂ (Nakai.Dic.SymbolQuotient η j)) ∧ Module.finrank ℂ (Nakai.Dic.SymbolQuotient η (2 * k + 1)) = Module.finrank ℂ (Nakai.Dic.SymbolQuotient
    ζ (2 * k + 1)) + 1 :=
  by exact @Nakai.Count.symbol_first_difference

theorem symbol_onset :
  ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → ∀ (j : ℕ), Nontrivial (Nakai.Dic.SymbolQuotient ζ j) ↔ 2 ≤ j :=
  by exact @Nakai.Count.symbol_onset

theorem symbol_period :
  ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → IsLeast {L | 0 < L ∧ Nakai.Count.SymbolStep ζ L} (Nat.lcm 4 (2 * k)) :=
  by exact @Nakai.Count.symbol_period

theorem symbol_cubic :
  ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂˣ), orderOf ζ = 2 * k → ∀ (r : ℕ), let L := Nat.lcm 4 (2 * k); ∃ b c d : ℚ, ∀ (n : ℕ), (Module.finrank ℂ
    (Nakai.Dic.SymbolQuotient ζ (r + n * L)) : ℚ) = (8 * ↑k - 1) / (24 * ↑k) * ↑L ^ 3 * ↑n ^ 3 + b * ↑n ^ 2 + c * ↑n + d :=
  by exact @Nakai.Count.symbol_cubic

theorem symbolSubstitution_fixed_iff :
  ∀ {G : Type u_1} [_inst : Group G] {F : Type u_2} {σ : Type u_3} [_inst_1 : Field F] [_inst_2 : Fintype σ] (ρ : G →* MvPolynomial σ F →ₐ[F] MvPolynomial σ
    F) [CharZero F] (p : MvPolynomial σ (MvPolynomial σ F)), (∀ (g : G), (Nakai.symbolSubstitution ρ g) p = p) ↔ ∀ (g : G) (r : MvPolynomial σ F),
    (Nakai.evalGradient F σ) p ((ρ g) r) = (ρ g) ((Nakai.evalGradient F σ) p r) :=
  by exact @Nakai.symbolSubstitution_fixed_iff

theorem fixed_polynomial_lift :
  ∀ {G : Type u_1} [_inst : Group G] {F : Type u_2} {σ : Type u_3} [_inst_1 : Field F] [_inst_2 : Fintype σ] (ρ : G →* MvPolynomial σ F →ₐ[F] MvPolynomial σ
    F) [CharZero F] [Fintype G] {j : ℕ} {p : MvPolynomial σ (MvPolynomial σ F)}, p ∈ MvPolynomial.homogeneousSubmodule σ (MvPolynomial σ F) j → (∀ (g : G),
    (Nakai.symbolSubstitution ρ g) p = p) → ∃ P ∈ Nakai.diffOrder F (MvPolynomial σ F) j, (Nakai.diagonalMap F (MvPolynomial σ F) j) P = (Nakai.evalGradient
    F σ) p ∧ ∀ (g : G) (r : MvPolynomial σ F), P ((ρ g) r) = (ρ g) (P r) :=
  by exact @Nakai.fixed_polynomial_lift

theorem fixed_detects :
  ∀ {G : Type u_1} {S : Type u_2} [_inst : Group G] [Fintype G] [_inst_2 : CommRing S] [IsDomain S] {K : Type u_3} [_inst_4 : CommRing K] [_inst_5 : Algebra
    K S] (ρ : G →* S →ₐ[K] S), Nakai.DetectsDerivations (Nakai.fixedRing ρ).val :=
  by exact @Nakai.fixed_detects

theorem fixed_strict :
  ∀ {G : Type u_1} {S : Type u_2} [_inst : Group G] [Fintype G] [_inst_2 : CommRing S] [IsDomain S] {K : Type u_3} [_inst_4 : CommRing K] [_inst_5 : Algebra
    K S] (ρ : G →* S →ₐ[K] S) {P : Module.End K S} {Q : Module.End K ↥(Nakai.fixedRing ρ)} {m : ℕ}, P ∈ Nakai.diffOrder K S m → (∀ (a : ↥(Nakai.fixedRing
    ρ)), P ↑a = ↑(Q a)) → ∀ (j : ℕ), P ∈ Nakai.diffOrder K S j ↔ Q ∈ Nakai.diffOrder K (↥(Nakai.fixedRing ρ)) j :=
  by exact @Nakai.fixed_strict

theorem fixed_unique :
  ∀ {G : Type u_1} {S : Type u_2} [_inst : Group G] [Fintype G] [_inst_2 : CommRing S] [IsDomain S] {K : Type u_3} [_inst_4 : CommRing K] [_inst_5 : Algebra
    K S] (ρ : G →* S →ₐ[K] S) {P P' : Module.End K S} {Q : Module.End K ↥(Nakai.fixedRing ρ)} {m n : ℕ}, P ∈ Nakai.diffOrder K S m → P' ∈ Nakai.diffOrder K S
    n → (∀ (a : ↥(Nakai.fixedRing ρ)), P ↑a = ↑(Q a)) → (∀ (a : ↥(Nakai.fixedRing ρ)), P' ↑a = ↑(Q a)) → P = P' :=
  by exact @Nakai.fixed_unique

theorem fixed_commutes :
  ∀ {G : Type u_1} {S : Type u_2} [_inst : Group G] [Fintype G] [_inst_2 : CommRing S] [IsDomain S] {K : Type u_3} [_inst_4 : CommRing K] [_inst_5 : Algebra
    K S] (ρ : G →* S →ₐ[K] S) {P : Module.End K S} {Q : Module.End K ↥(Nakai.fixedRing ρ)} {m : ℕ}, P ∈ Nakai.diffOrder K S m → (∀ (a : ↥(Nakai.fixedRing
    ρ)), P ↑a = ↑(Q a)) → ∀ (g : G) (a : S), P ((ρ g) a) = (ρ g) (P a) :=
  by exact @Nakai.fixed_commutes

theorem polynomial_descent :
  ∀ {G : Type u_1} [_inst : Group G] [Fintype G] {F : Type u_2} {σ : Type u_3} [_inst_2 : Field F] [CharZero F] [Fintype σ] (act : G →* MvPolynomial σ F
    →ₐ[F] MvPolynomial σ F) {j : ℕ} {p : MvPolynomial σ (MvPolynomial σ F)}, p ∈ MvPolynomial.homogeneousSubmodule σ (MvPolynomial σ F) j →
    Nakai.EquivariantGradient act p → ∃ P ∈ Nakai.diffOrder F (MvPolynomial σ F) j, (Nakai.diagonalMap F (MvPolynomial σ F) j) P = (Nakai.evalGradient F σ) p
    ∧ ∃ Q ∈ Nakai.diffOrder F (↥(Nakai.fixedRing act)) j, Nakai.Restricts (Nakai.fixedRing act).val P Q :=
  by exact @Nakai.polynomial_descent

theorem fixed_gradient_injective :
  ∀ {G : Type u_1} [_inst : Group G] [Fintype G] {F : Type u_2} {σ : Type u_3} [_inst_2 : Field F] [CharZero F] [Fintype σ] (act : G →* MvPolynomial σ F
    →ₐ[F] MvPolynomial σ F) {j : ℕ} {p q : MvPolynomial σ (MvPolynomial σ F)}, p ∈ MvPolynomial.homogeneousSubmodule σ (MvPolynomial σ F) j → q ∈
    MvPolynomial.homogeneousSubmodule σ (MvPolynomial σ F) j → Nakai.EquivariantGradient act p → Nakai.EquivariantGradient act q → (∀ (a : ↥(Nakai.fixedRing
    act)), (Nakai.evalGradient F σ) p ↑a = (Nakai.evalGradient F σ) q ↑a) → p = q :=
  by exact @Nakai.fixed_gradient_injective

theorem fixed_principal_iff :
  ∀ {G : Type u_1} [_inst : Group G] [Fintype G] {F : Type u_2} {σ : Type u_3} [_inst_2 : Field F] [CharZero F] [_inst_4 : Fintype σ] (act : G →*
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F) {j : ℕ} {D : Module.End F ↥(Nakai.fixedRing act)}, D ∈ Nakai.diffOrder F (↥(Nakai.fixedRing act)) j → ((∃ P ∈
    Nakai.diffOrder F (MvPolynomial σ F) j, ∃ Q, Nakai.Restricts (Nakai.fixedRing act).val P Q ∧ D - Q ∈ Nakai.lowerOrder F (↥(Nakai.fixedRing act)) j) ↔ ∃!
    p, p ∈ MvPolynomial.homogeneousSubmodule σ (MvPolynomial σ F) j ∧ (∀ (g : G), (Nakai.symbolSubstitution act g) p = p) ∧ ∀ (a : ↥(Nakai.fixedRing act)),
    (Nakai.evalGradient F σ) p ↑a = ↑((Nakai.diagonalMap F (↥(Nakai.fixedRing act)) j) D a)) :=
  by exact @Nakai.fixed_principal_iff

theorem fixed_polynomial_iff :
  ∀ {G : Type u_1} [_inst : Group G] {F : Type u_2} {σ : Type u_3} [_inst_1 : Field F] [_inst_2 : Fintype σ] (ρ : G →* MvPolynomial σ F →ₐ[F] MvPolynomial σ
    F) [CharZero F] [Fintype G] {j : ℕ} {p : MvPolynomial σ (MvPolynomial σ F)}, p ∈ MvPolynomial.homogeneousSubmodule σ (MvPolynomial σ F) j → ((∀ (g : G),
    (Nakai.symbolSubstitution ρ g) p = p) ↔ ∃ P ∈ Nakai.diffOrder F (MvPolynomial σ F) j, (Nakai.diagonalMap F (MvPolynomial σ F) j) P = (Nakai.evalGradient
    F σ) p ∧ ∀ (g : G) (r : MvPolynomial σ F), P ((ρ g) r) = (ρ g) (P r)) :=
  by exact @Nakai.fixed_polynomial_iff

theorem coinvariant_fiber :
  ∀ {F : Type u_1} {A : Type u_2} [_inst : Field F] [_inst_1 : CommRing A] [_inst_2 : Algebra F A] {U : Nakai.Pieces F A} {G : Type u_3} [_inst_3 : Group G]
    (L : Nakai.LocalAction U G) [Fintype G] [CharZero F] (j : ℕ), Nonempty (L.fixed.reducedDefect L.coeff j ≃ₗ[F] L.atPoint.classDefect j) :=
  by exact fun {_ _} [_] [_] [_] {_ _} [_] L [_] [_] j => ⟨L.coinvariant_fiber j⟩

end Nakai.Verified
