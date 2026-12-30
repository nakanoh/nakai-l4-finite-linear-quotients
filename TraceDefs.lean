module

public import GeneratorsInvariant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Polynomial.Roots

/-! Bihomogeneous polynomial functions on the point and covector planes. -/

@[expose] public section
noncomputable section
namespace Nakai.Dic

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quadDeg (w : Quad) : ℕ × ℕ := (w.1 + w.2.1, w.2.2.1 + w.2.2.2)

def balanced (k : ℕ) (w : Quad) : Prop :=
  w.1 + w.2.2.2 ≡ w.2.1 + w.2.2.1 [MOD 2*k]

def quadMon (w : Quad) : Observable :=
  X^w.1 * Y^w.2.1 * U^w.2.2.1 * V^w.2.2.2

def homogeneous (i j : ℕ) : Submodule ℂ Observable :=
  Submodule.span ℂ {f | ∃ w : Quad, quadDeg w = (i,j) ∧ f = quadMon w}

def invariantPart (ζ : ℂˣ) (i j : ℕ) : Submodule ℂ Observable where
  carrier := {f | f ∈ homogeneous i j ∧ invariant ζ f}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,h'⟩
    exact ⟨Submodule.add_mem _ ha hb, fun g hg p => by rw [Pi.add_apply, Pi.add_apply, h g hg p, h' g hg p]⟩
  smul_mem' := by
    rintro c a ⟨ha,h⟩
    exact ⟨Submodule.smul_mem _ c ha, fun g hg p => by rw [Pi.smul_apply, Pi.smul_apply, h g hg p]⟩


open Polynomial (C)

private theorem isolateQuad (s : Finset Quad) (n : Quad → ℕ)
    (a : Quad → ℂ) (d : ℕ)
    (h : ∀ x : ℂ, ∑ i ∈ s, a i * x^(n i) = 0) :
    ∑ i ∈ s with d = n i, a i = 0 := by
  have hp : ∑ i ∈ s, C (a i) * Polynomial.X^(n i) = 0 := by
    have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    apply Polynomial.funext
    intro x
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] using h x
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hp
  simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero, Finset.sum_filter] using hc

theorem quadMon_linearIndependent : LinearIndependent ℂ quadMon := by
  classical
  rw [linearIndependent_iff']
  intro s a h w hw
  have hv (x y u : ℂ) := isolateQuad s (·.2.2.2)
      (fun b => a b * x^b.1 * y^b.2.1 * u^b.2.2.1) w.2.2.2 (fun v => by
    have he := congrFun h ((x,y),(u,v))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      quadMon, X, Y, U, V, Pi.mul_apply, Pi.pow_apply, mul_assoc] using he)
  let sv := s.filter (fun b => w.2.2.2 = b.2.2.2)
  have hu (x y : ℂ) := isolateQuad sv (·.2.2.1)
      (fun b => a b * x^b.1 * y^b.2.1) w.2.2.1 (hv x y)
  let su := sv.filter (fun b => w.2.2.1 = b.2.2.1)
  have hy (x : ℂ) := isolateQuad su (·.2.1) (fun b => a b * x^b.1) w.2.1 (hu x)
  let sy := su.filter (fun b => w.2.1 = b.2.1)
  have hx := isolateQuad sy (·.1) a w.1 hy
  have hm : w ∈ sy.filter (fun b => w.1 = b.1) := by
    simp only [sy, su, sv, Finset.mem_filter, hw, and_self]
  rw [Finset.sum_eq_single_of_mem w hm] at hx
  · exact hx
  · intro b hb hn
    simp only [sy, su, sv, Finset.mem_filter] at hb
    obtain ⟨⟨⟨⟨_,hv'⟩,hu'⟩,hy'⟩,hx'⟩ := hb
    exact (hn (Prod.ext hx' (Prod.ext hy' (Prod.ext hu' hv'))).symm).elim

end Nakai.Dic
end
