module

public import GeneratorsInvariant
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A basis for the algebra of the seven binary dihedral generators

We prove linear independence in the ring of complex functions itself. This
gives an alternative to the primitive polynomial argument in §8.2. Make two
triangular changes of vectors, using (8) and (9). Substitute
`u = y (Q + xyE)`, `v = x (xyE - Q)`. Extracting the lowest power of `y`
leaves a single monomial in `x, Q, E` for each vector. The four exponents
recover the original index, so no finite relation can survive.
-/

@[expose] public section
noncomputable section
namespace Nakai.Dic

/-- The three exponent families in (10). Indices are kept separate from values
so independence also rules out coincidences of different standard words. -/
@[ext] structure StandardWord where
  z : ℕ
  h : ℕ
  p : ℕ
  q : ℕ
  e : ℕ
  g : ℕ
  f : ℕ
  valid : (z = 0 ∧ h = 0 ∧ (p < 2 ∨ g < 2)) ∨
    (z = 0 ∧ h = 1 ∧ e = 0 ∧ (p = 0 ∨ g = 0)) ∨
    (z = 1 ∧ h = 0 ∧ g = 0 ∧ f = 0)

/-- Evaluate a standard word in the actual generators on point-covector pairs. -/
def standardValue (k : ℕ) (i : StandardWord) : Observable :=
  mon (forms k X Y U V) i.z i.h i.p i.q i.e i.g i.f

theorem standard_range (k : ℕ) :
    Set.range (standardValue k) = standard (forms k X Y U V) := by
  ext r
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨z,h,p,q,e,g,f,hi⟩ := i
    rcases hi with ⟨rfl,rfl,hpg⟩ | ⟨rfl,rfl,rfl,hpg⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact Or.inl ⟨p,q,e,g,f,hpg,rfl⟩
    · exact Or.inr (Or.inl ⟨p,q,g,f,hpg,rfl⟩)
    · exact Or.inr (Or.inr ⟨p,q,e,rfl⟩)
  · rintro (⟨p,q,e,g,f,hpg,rfl⟩ | ⟨p,q,g,f,hpg,rfl⟩ | ⟨p,q,e,rfl⟩)
    · exact ⟨⟨0,0,p,q,e,g,f,Or.inl ⟨rfl,rfl,hpg⟩⟩,rfl⟩
    · exact ⟨⟨0,1,p,q,0,g,f,Or.inr (Or.inl ⟨rfl,rfl,rfl,hpg⟩)⟩,rfl⟩
    · exact ⟨⟨1,0,p,q,e,0,0,Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)⟩,rfl⟩

theorem standard_span (k : ℕ) (hk : 0 < k) :
    Submodule.span ℂ (Set.range (standardValue k)) =
      (generated (forms k X Y U V)).toSubmodule := by
  rw [standard_range, span_standard_forms k hk]

namespace StandardWord

private def extra (i : StandardWord) : ℕ := if 0 < i.p ∧ 0 < i.g then 1 else 0
private def hh (i : StandardWord) : ℕ := i.h + i.z + i.extra
private def pp (i : StandardWord) : ℕ := i.p - i.extra
private def gg (i : StandardWord) : ℕ := i.g - i.extra
private def ee (i : StandardWord) : ℕ := i.e + i.extra

private def yExp (i : StandardWord) : ℕ := 2 * (i.q + i.ee + i.gg) + i.hh
private def xExp (k : ℕ) (i : StandardWord) : ℕ := i.yExp + 2*k*(i.hh+i.pp+i.f)
private def qExp (i : StandardWord) : ℕ := i.pp + i.q + i.z

private theorem reduced (i : StandardWord) :
    i.hh ≤ 1 ∧ (i.pp = 0 ∨ i.gg = 0) ∧
    (i.z = 0 ∨ (i.z = 1 ∧ i.f = 0 ∧ i.gg = 0)) ∧
    (i.extra = 0 ∨ i.extra = 1) ∧
    (i.extra = 1 ↔ i.hh = 1 ∧ i.z = 0 ∧ 0 < i.ee) ∧
    i.pp + i.extra = i.p ∧ i.gg + i.extra = i.g := by
  have hi := i.valid
  unfold hh pp gg ee extra
  split <;> omega

private theorem recover {p g q f z P G Q F Z : ℕ}
    (pg : p = 0 ∨ g = 0) (PG : P = 0 ∨ G = 0)
    (hz : z = 0 ∨ (z = 1 ∧ f = 0 ∧ g = 0))
    (hZ : Z = 0 ∨ (Z = 1 ∧ F = 0 ∧ G = 0))
    (hq : p + q + z = P + Q + Z) (hg : q + g = Q + G)
    (hf : p + f = P + F) :
    p = P ∧ g = G ∧ q = Q ∧ f = F ∧ z = Z := by
  omega

private theorem exps_inj {k : ℕ} (hk : 0 < k) {i j : StandardWord}
    (hy : i.yExp = j.yExp) (hx : xExp k i = xExp k j)
    (hq : i.qExp = j.qExp) (he : i.ee = j.ee) : i = j := by
  obtain ⟨hi, pi, zi, ei, vi, ai, bi⟩ := i.reduced
  obtain ⟨hj, pj, zj, ej, vj, aj, bj⟩ := j.reduced
  unfold xExp at hx
  rw [hy] at hx
  have hf := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*k) (Nat.add_left_cancel hx)
  unfold yExp at hy
  have hhij : i.hh = j.hh := by clear * - hi hj hy; omega
  obtain ⟨hp,hg,hq',hf',hz⟩ := recover pi pj zi zj hq (by clear * - hhij hy he; omega)
    (by clear * - hhij hf; omega)
  have hd : i.extra = j.extra := by
    rw [hhij,hz,he] at vi
    exact (show i.extra = j.extra by clear * - vi vj ei ej; omega)
  unfold hh at hhij
  unfold ee at he
  refine StandardWord.ext hz ?_ ?_ hq' ?_ ?_ hf'
  · rw [hd,hz] at hhij; exact Nat.add_right_cancel (Nat.add_right_cancel hhij)
  · rw [← ai,← aj,hp,hd]
  · rw [hd] at he; exact Nat.add_right_cancel he
  · rw [← bi,← bj,hg,hd]

end StandardWord

namespace StandardWord

private def coeffScale (i : StandardWord) : ℂ := if i.extra = 1 then -(1/2) else 1

/-- Replace `z` by `z + k f e`, and replace the unique simultaneous factor
`g p` (when present) by `-h e / 2`. The difference lies in the unmodified part. -/
private def triangular (k : ℕ) (i : StandardWord) : Observable :=
  let a := forms k X Y U V
  i.coeffScale • ((a.z + (k:Observable) * a.f * a.e)^i.z * a.h^(i.h+i.extra) *
    a.p^i.pp * a.q^i.q * a.e^i.ee * a.g^i.gg * a.f^i.f)

private def plain (i : StandardWord) : Prop := i.z = 0 ∧ i.extra = 0

private theorem plain_eq (k : ℕ) {i : StandardWord} (hi : i.plain) :
    standardValue k i = triangular k i := by
  simp [triangular, standardValue, mon, coeffScale, pp, gg, ee, hi.1, hi.2]

private theorem triangular_step (k : ℕ) (hk : 0 < k) (i : StandardWord) :
    i.plain ∨ ∃ (j : StandardWord) (c : ℂ), j.plain ∧
      standardValue k i = triangular k i + c • triangular k j := by
  let a := forms k X Y U V
  by_cases hz : i.z = 0
  · by_cases ht : i.extra = 0
    · exact Or.inl ⟨hz,ht⟩
    have ⟨_,hp,_,hs,_,ha,hb⟩ := i.reduced
    have hh : i.h = 0 := by
      have hc := i.reduced.1
      unfold StandardWord.hh at hc
      omega
    have hs' : i.extra = 1 := hs.resolve_left ht
    let j : StandardWord :=
      ⟨0,0,i.pp,i.q+1,i.e,i.gg,i.f+1,Or.inl ⟨rfl,rfl,by omega⟩⟩
    have hj : j.plain := by
      refine ⟨rfl,?_⟩
      change (if 0 < i.pp ∧ 0 < i.gg then 1 else 0) = 0
      split <;> omega
    refine Or.inr ⟨j,1/2,hj,?_⟩
    rw [← plain_eq k hj]
    change mon a i.z i.h i.p i.q i.e i.g i.f =
      i.coeffScale • ((a.z + (k:Observable) * a.f * a.e)^i.z * a.h^(i.h+i.extra) *
        a.p^i.pp * a.q^i.q * a.e^i.ee * a.g^i.gg * a.f^i.f) +
      (1/2:ℂ) • mon a 0 0 i.pp (i.q+1) i.e i.gg (i.f+1)
    have he : a.h*a.e = a.f*a.q - 2*a.g*a.p := (relations_forms k hk X Y U V).2.1
    simp only [mon, coeffScale, ee, hs', ite_true, hz, hh, zero_add,
      pow_one, pow_zero, one_mul, ← ha, ← hb, pow_add]
    funext t
    have ht' := congrFun he t
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
      Pi.ofNat_apply] at ht' ⊢
    linear_combination (1/2 * a.p t ^ i.pp * a.q t ^ i.q * a.e t ^ i.e *
      a.g t ^ i.gg * a.f t ^ i.f) * ht'
  · have hz1 : i.z = 1 ∧ i.h = 0 ∧ i.g = 0 ∧ i.f = 0 := by
      rcases i.valid with a | a | a
      · exact (hz a.1).elim
      · exact (hz a.1).elim
      · exact a
    let j : StandardWord :=
      ⟨0,0,i.p,i.q,i.e+1,0,1,Or.inl ⟨rfl,rfl,Or.inr (by decide)⟩⟩
    have hj : j.plain := by simp [j, plain, extra]
    refine Or.inr ⟨j,-(k:ℂ),hj,?_⟩
    rw [← plain_eq k hj]
    obtain ⟨hz',hh,hg,hf⟩ := hz1
    have ht : i.extra = 0 := by simp [extra, hg]
    simp only [standardValue, triangular, coeffScale, hz', hh, hg, hf, ht, mon, j,
      pp, gg, ee, Nat.sub_zero, Nat.add_zero, zero_ne_one, ite_false, one_smul,
      pow_zero, pow_one, mul_one, one_mul]
    funext t
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
      Pi.natCast_apply]
    ring

private def param (x y Q E : ℂ) : Phase :=
  ((x,y),(y*(Q+x*y*E), x*(x*y*E-Q)))

private theorem param_forms (k : ℕ) (hk : 0 < k) (x y Q E : ℂ) :
    let a := forms k X Y U V
    let t := param x y Q E
    let H := x*(x^(2*k)-y^(2*k))
    let F := x^(2*k)+y^(2*k)
    a.f t = F ∧ a.g t = y^2*x^2 ∧ a.h t = y*H ∧
    a.p t = F*Q-y*H*E ∧ a.q t = y^2*(2*x^2*Q) ∧ a.e t = y^2*(2*x^2*E) ∧
    a.z t + (k:ℂ)*a.f t*a.e t = (2*((k:ℂ)+1))*y*H*Q := by
  have hx : x^(2*k-1)*x = x^(2*k) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hy : y^(2*k-1)*y = y^(2*k) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  simp only [forms, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.natCast_apply, Pi.ofNat_apply, X, Y, U, V, param]
  refine ⟨trivial,by ring,by ring,?_,by ring,by ring,by ring⟩
  rw [← hx,← hy]
  ring

/-- The polynomial remaining after removing the common power of y. -/
private def body {R : Type*} [CommRing R] (k : ℕ) (i : StandardWord) (x y Q E : R) : R :=
  let H := x*(x^(2*k)-y^(2*k))
  let F := x^(2*k)+y^(2*k)
  (2*((k:R)+1))^i.z * H^i.hh * Q^i.z *
    (F*Q-y*H*E)^i.pp * (2*x^2*Q)^i.q * (2*x^2*E)^i.ee * (x^2)^i.gg * F^i.f

private theorem eval_triangular (k : ℕ) (hk : 0 < k) (i : StandardWord) (x y Q E : ℂ) :
    triangular k i (param x y Q E) =
    i.coeffScale * body k i x y Q E * y^i.yExp := by
  obtain ⟨hf,hg,hh,hp,hq,he,hz⟩ := param_forms k hk x y Q E
  simp only [triangular, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply,
    Pi.add_apply, Pi.natCast_apply]
  rw [hz,hf,hg,hh,hp,hq,he]
  unfold body yExp StandardWord.hh
  simp only [pow_add,mul_pow]
  ring

private def scalar (k : ℕ) (i : StandardWord) : ℂ :=
  i.coeffScale * (2*((k:ℂ)+1))^i.z * 2^(i.q+i.ee)

private theorem scalar_ne (k : ℕ) (i : StandardWord) : scalar k i ≠ 0 := by
  have h : i.coeffScale ≠ 0 := by unfold coeffScale; split <;> norm_num
  have hc : (k:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show k + 1 ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero h (pow_ne_zero _ (mul_ne_zero two_ne_zero hc)))
    (pow_ne_zero _ two_ne_zero)

private theorem eval_body (k : ℕ) (hk : 0 < k) (i : StandardWord) (x Q E : ℂ) :
    i.coeffScale * body k i x 0 Q E =
    scalar k i * E^i.ee * Q^i.qExp * x^(xExp k i) := by
  simp only [body, zero_pow (show 2*k ≠ 0 by omega), add_zero, sub_zero, zero_mul]
  unfold scalar xExp yExp qExp
  simp only [mul_pow, pow_add, pow_mul]
  ring

open Polynomial (C)

private def poly (k : ℕ) (i : StandardWord) (x Q E : ℂ) : Polynomial ℂ :=
  C i.coeffScale * body k i (C x) Polynomial.X (C Q) (C E)

private theorem eval_poly (k : ℕ) (i : StandardWord) (x Q E y : ℂ) :
    (poly k i x Q E).eval y = i.coeffScale * body k i x y Q E := by
  simp [poly,body]

private theorem coeff_poly (k : ℕ) (hk : 0 < k) (i : StandardWord) (x Q E : ℂ) :
    (poly k i x Q E).coeff 0 = scalar k i * E^i.ee * Q^i.qExp * x^(xExp k i) := by
  rw [Polynomial.coeff_zero_eq_eval_zero,eval_poly,eval_body k hk]

private theorem isolate (s : Finset StandardWord) (n : StandardWord → ℕ)
    (a : StandardWord → ℂ) (d : ℕ)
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

private theorem initial_sum (k : ℕ) (hk : 0 < k)
    (s : Finset StandardWord) (a : StandardWord → ℂ) (d : ℕ)
    (hm : ∀ i ∈ s, d ≤ i.yExp)
    (h : ∑ i ∈ s, a i • triangular k i = 0) (x Q E : ℂ) :
    ∑ i ∈ s with d = i.yExp, a i * scalar k i * E^i.ee * Q^i.qExp * x^(xExp k i) = 0 := by
  have hp : ∑ i ∈ s, C (a i) * (poly k i x Q E * Polynomial.X^i.yExp) = 0 := by
    have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    apply Polynomial.funext
    intro y
    have hv := congrFun h (param x y Q E)
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, eval_poly,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, eval_triangular k hk] using hv
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_filter]
  refine Eq.trans ?_ hc
  apply Finset.sum_congr rfl
  intro i hi
  rcases (hm i hi).eq_or_lt with rfl | hl
  · rw [ite_eq_left rfl, ite_eq_left le_rfl, Nat.sub_self, coeff_poly k hk]
    ring
  · rw [ite_eq_right hl.ne, ite_eq_right (not_le.mpr hl), mul_zero]

private theorem triangular_independent (k : ℕ) (hk : 0 < k) :
    LinearIndependent ℂ (triangular k) := by
  classical
  rw [linearIndependent_iff']
  intro s a h i hi
  by_contra hn
  let S := s.filter (fun j => a j ≠ 0)
  obtain ⟨j,hj,hm⟩ := S.exists_min_image yExp ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  have hs : ∑ b ∈ S, a b • triangular k b = 0 := by
    refine (Finset.sum_filter_of_ne ?_).trans h
    intro b _ hb ha
    exact hb (by rw [ha,zero_smul])
  have hx (E Q : ℂ) := isolate (S.filter (fun b => j.yExp = b.yExp)) (xExp k)
    (fun b => a b * scalar k b * E^b.ee * Q^b.qExp) (xExp k j)
    (fun x => initial_sum k hk S a j.yExp hm hs x Q E)
  let S₁ := (S.filter (fun b => j.yExp = b.yExp)).filter (fun b => xExp k j = xExp k b)
  have hq (E : ℂ) := isolate S₁ qExp (fun b => a b * scalar k b * E^b.ee) j.qExp (hx E)
  let S₂ := S₁.filter (fun b => j.qExp = b.qExp)
  have he := isolate S₂ ee (fun b => a b * scalar k b) j.ee hq
  have hj' : j ∈ S₂.filter (fun b => j.ee = b.ee) := by
    simp only [S₂, S₁, Finset.mem_filter, hj, and_self]
  rw [Finset.sum_eq_single_of_mem j hj'] at he
  · exact mul_ne_zero (Finset.mem_filter.mp hj).2 (scalar_ne k j) he
  · intro b hb hb'
    simp only [S₂, S₁, Finset.mem_filter] at hb
    obtain ⟨⟨⟨⟨_,hy⟩,hx'⟩,hq'⟩,he'⟩ := hb
    exact (hb' (exps_inj hk hy hx' hq' he').symm).elim

end StandardWord

open StandardWord

/-- Linear independence of all three families of (10) in the algebra of
complex functions on the point-covector space. -/
theorem standard_independent (k : ℕ) (hk : 0 < k) :
    LinearIndependent ℂ (standardValue k) := by
  classical
  have ht := triangular_independent k hk
  rw [linearIndependent_iff']
  intro s a h
  have vanish (i : StandardWord) (hi : i ∈ s) (hn : ¬i.plain) : a i = 0 := by
    have hsep := ht.notMem_span_image (show i ∉ {j | j ≠ i} by simp)
    obtain ⟨L,hnz,hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hsep inferInstance
    have hzero (j : StandardWord) (hj : j ≠ i) : L (triangular k j) = 0 := by
      have hv : triangular k j ∈ Submodule.span ℂ (triangular k '' {j | j ≠ i}) :=
        Submodule.subset_span ⟨j,hj,rfl⟩
      have hm := Submodule.mem_map_of_mem (f := L) hv
      rw [hL] at hm
      exact hm
    have hval (j : StandardWord) : L (standardValue k j) = L (triangular k j) := by
      rcases triangular_step k hk j with hj | ⟨b,c,hb,he⟩
      · rw [plain_eq k hj]
      · have hbi : b ≠ i := fun hbi => hn (hbi ▸ hb)
        rw [he,map_add,map_smul,hzero b hbi,smul_zero,add_zero]
    have hsum := congrArg L h
    simp only [map_sum, map_smul, hval, smul_eq_mul, map_zero] at hsum
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by rw [hzero j hji,mul_zero])] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hnz
  refine linearIndependent_iff'.mp ht s a ?_
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i hi
  by_cases hp : i.plain
  · rw [plain_eq k hp]
  · rw [vanish i hi hp,zero_smul,zero_smul]

/-- Each finite collection of standard words contributes exactly its cardinality
to dimension. The indices may, for example, specify a fixed bidegree. -/
theorem standard_finrank (k : ℕ) (hk : 0 < k) (s : Finset StandardWord) :
    Module.finrank ℂ (Submodule.span ℂ (standardValue k '' (s : Set StandardWord))) =
      s.card := by
  have h := (standard_independent k hk).comp (fun i : s => i.val) Subtype.val_injective
  have he : Set.range (standardValue k ∘ fun i : s => i.val) =
      standardValue k '' (s : Set StandardWord) := by
    ext x
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [← he,finrank_span_eq_card h,Fintype.card_coe]

/-- Bidegree in the point variables and in the covector variables, respectively. -/
def standardDeg (k : ℕ) (w : StandardWord) : ℕ × ℕ :=
  ((2*k+1)*w.z+(2*k+2)*w.h+(2*k-1)*w.p+3*w.q+w.e+4*w.g+2*k*w.f, w.z+w.p+w.q+w.e)

end Nakai.Dic
