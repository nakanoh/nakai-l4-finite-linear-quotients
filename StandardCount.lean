module

public import Independent
public import Elimination
public import Bigraded

/-!
# Counting the standard words

Product exponents for p and g are restricted by a deleted quadrant, whose
translation contributes a single monomial factor to the numerator. All
remaining exponents are free. Counting the disjoint union in (10) gives (11).
-/

@[expose] public section
noncomputable section
namespace Nakai.Count

namespace WordCount

abbrev Good (n : ℕ) := {a : ℕ × ℕ // a.1 < n ∨ a.2 < n}
abbrev Core (n : ℕ) := Good n × (ℕ × ℕ)
abbrev Model := (Core 2 × ℕ) ⊕ Core 1 ⊕ (ℕ × ℕ × ℕ)

/-- The f, g, p, q, e family, the h family and the z family. -/
def word : Model → Dic.StandardWord
  | .inl ((a,(q,f)),e) => ⟨0, 0, a.val.1, q, e, a.val.2, f, Or.inl ⟨rfl,rfl,a.property⟩⟩
  | .inr (.inl (a,(q,f))) => ⟨0, 1, a.val.1, q, 0, a.val.2, f,
      Or.inr (Or.inl ⟨rfl,rfl,rfl,by have := a.property; omega⟩)⟩
  | .inr (.inr (p,q,e)) => ⟨1,0,p,q,e,0,0,Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)⟩

theorem word_bijective : Function.Bijective word := by
  constructor
  · rintro (⟨⟨⟨⟨p,g⟩,hp⟩,q,f⟩,e⟩ | ⟨⟨⟨p,g⟩,hp⟩,q,f⟩ | ⟨p,q,e⟩)
      (⟨⟨⟨⟨u,v⟩,hu⟩,w,x⟩,y⟩ | ⟨⟨⟨u,v⟩,hu⟩,w,x⟩ | ⟨u,w,y⟩)
    all_goals simp [word]
    all_goals grind
  · rintro ⟨z,h,p,q,e,g,f,valid⟩
    rcases valid with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,rfl,h⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨.inl ((⟨(p,g),h⟩, q, f), e), rfl⟩
    · exact ⟨.inr (.inl (⟨(p,g),by simp; omega⟩,q,f)), rfl⟩
    · exact ⟨.inr (.inr (p,q,e)), rfl⟩

/-- Remove the quadrant where both p and g are at least n. -/
def quadrant (n : ℕ) : (Good n ⊕ (ℕ × ℕ)) → (ℕ × ℕ)
  | .inl a => a.val
  | .inr (p,g) => (p+n, g+n)

theorem quadrant_bijective (n : ℕ) : Function.Bijective (quadrant n) := by
  constructor
  · rintro (⟨⟨p,g⟩,hp⟩|⟨p,g⟩) (⟨⟨u,v⟩,hu⟩|⟨u,v⟩)
    all_goals simp [quadrant] at *
    all_goals omega
  · rintro ⟨p,g⟩
    by_cases h : p < n ∨ g < n
    · exact ⟨.inl ⟨(p,g),h⟩, rfl⟩
    · exact ⟨.inr (p-n,g-n), by simp [quadrant]; omega⟩

private theorem clear_den {B : Type*} [CommRing B] (s t a p F G P Q E u : B)
    (hf : F * (1 - a) = 1) (hg : G * (1 - s^4) = 1)
    (hp : P * (1 - p) = 1) (hq : Q * (1 - s^3*t) = 1)
    (he : E * (1 - s*t) = 1)
    (hu : u =
      P*G*(1-a^2*s^6*t^2)*(Q*F)*E
        + (a*s^2*(P*G*(1-a*s^3*t)*(Q*F)) + a*s*t*(P*(Q*E)))) :
    u * ((1-a)*(1-s^4)*(1-p)*(1-s^3*t)*(1-s*t)) = Series.normalNum s t a := by
  rw [hu]
  generalize hi : (1-a^2*s^6*t^2) = I
  generalize hj : (1-a*s^3*t) = J
  have aux (A D L M N : B) :
      (P*G*I*(Q*F)*E + (a*s^2*(P*G*J*(Q*F)) + a*s*t*(P*(Q*E)))) * (A*D*L*M*N) =
      I * (F*A) * (G*D) * (P*L) * (Q*M) * (E*N)
        + (a*s^2*J*(F*A)*(G*D)*(P*L)*(Q*M)*N + a*s*t*A*D*(P*L)*(Q*M)*(E*N)) := by ring
  rw [aux, hf, hg, hp, hq, he, Series.normalNum, hi, hj]
  simp only [mul_one, add_assoc]

def pairDeg (k : ℕ) := times (axis (2*k-1,1)) (axis (4,0))

def goodDeg (k n : ℕ) (a : Good n) := pairDeg k a.val
def coreDeg (k n : ℕ) := times (goodDeg k n) (times (axis (3,1)) (axis (2*k,0)))
def topDeg (k : ℕ) := times (coreDeg k 2) (axis (1,1))
def zDeg (k : ℕ) := times (axis (2*k-1,1)) (times (axis (3,1)) (axis (1,1)))

def modelDeg (k : ℕ) : Model → Deg :=
  Sum.elim (topDeg k) (Sum.elim (fun a => ((2*k+2,0) : Deg) + coreDeg k 1 a)
    (fun b => ((2*k+1,1) : Deg) + zDeg k b))

theorem degree_word (k : ℕ) (a : Model) :
    Dic.standardDeg k (word a) = modelDeg k a := by
  rcases a with ⟨⟨⟨⟨p,g⟩,hp⟩,q,f⟩,e⟩ | ⟨⟨⟨p,g⟩,hp⟩,q,f⟩ | ⟨p,q,e⟩
  all_goals apply Prod.ext
  all_goals
    simp [word, Dic.standardDeg, modelDeg, topDeg, coreDeg, zDeg, goodDeg, pairDeg,
      times, axis]
  all_goals ring

theorem quadrant_degree (k n : ℕ) (a : Good n ⊕ (ℕ × ℕ)) :
    pairDeg k (quadrant n a) = Sum.elim (goodDeg k n)
      (fun p => pairDeg k (n,n) + pairDeg k p) a := by
  rcases a with a | ⟨p,g⟩
  · rfl
  · apply Prod.ext <;> simp [quadrant, pairDeg, times, axis] <;> ring

private theorem weight_one (k : ℕ) (hk : 2 ≤ k) :
    weight (pairDeg k (1,1)) = x^(2*k)*x^3*y := by
  simp only [weight, pairDeg, times, axis, Prod.fst_add, Prod.snd_add, mul_one, add_zero, pow_one]
  rw [← pow_add, show 2*k-1+4 = 2*k+3 by omega]

private theorem weight_two (k : ℕ) (hk : 2 ≤ k) :
    weight (pairDeg k (2,2)) = (x^(2*k))^2*x^6*y^2 := by
  simp only [weight, pairDeg, times, axis, Prod.fst_add, Prod.snd_add, one_mul, zero_mul, add_zero]
  rw [← pow_mul, ← pow_add, show (2*k-1)*2+4*2 = 2*k*2+6 by omega]

theorem lf_variants {α β : Type} {d : α → Deg} {e : β → Deg} (hd : LocFin d)
    (he : LocFin e) : LocFin (Sum.elim d e) := by
  intro c
  have := hd c
  have := he c
  exact Finite.of_equiv ({a // d a = c} ⊕ {b // e b = c}) (Equiv.subtypeSum (p := fun z => Sum.elim d e z = c)).symm

theorem lf_pair (k : ℕ) : LocFin (pairDeg k) :=
  lf_times (lf_axis (2*k-1,1) (by simp)) (lf_axis (4,0) (by decide))

theorem lf_good (k n : ℕ) : LocFin (goodDeg k n) :=
  lf_sub (lf_pair k) (fun a => a.1 < n ∨ a.2 < n)

theorem lf_core (k n : ℕ) (hk : 2 ≤ k) : LocFin (coreDeg k n) :=
  lf_times (lf_good k n) (lf_times (lf_axis (3,1) (by decide))
    (lf_axis (2*k,0) (by simp; omega)))

theorem lf_top (k : ℕ) (hk : 2 ≤ k) : LocFin (topDeg k) :=
  lf_times (lf_core k 2 hk) (lf_axis (1,1) (by decide))

theorem lf_z (k : ℕ) : LocFin (zDeg k) :=
  lf_times (lf_axis (2*k-1,1) (by simp)) (lf_times (lf_axis (3,1) (by decide))
    (lf_axis (1,1) (by decide)))

theorem lf_model (k : ℕ) (hk : 2 ≤ k) : LocFin (modelDeg k) :=
  lf_variants (lf_top k hk) (lf_variants (lf_shift (lf_core k 1 hk) _) (lf_shift (lf_z k) _))

theorem H_good (k n : ℕ) :
    H (goodDeg k n) = H (axis (2*k-1,1)) * H (axis (4,0)) * (1-weight (pairDeg k (n,n))) := by
  have h := H_congr (quadrant n) (quadrant_bijective n) (quadrant_degree k n)
  rw [H_sum _ _ (lf_good k n) (lf_shift (lf_pair k) _), H_shift] at h
  rw [← H_times (lf_axis (2*k-1,1) (by simp)) (lf_axis (4,0) (by decide))]
  change H (goodDeg k n) = H (pairDeg k) * (1-weight (pairDeg k (n,n)))
  rw [mul_sub, mul_one, mul_comm (H (pairDeg k))]
  exact eq_sub_of_add_eq h

theorem H_core (k n : ℕ) (hk : 2 ≤ k) :
    H (coreDeg k n) = H (axis (2*k-1,1)) * H (axis (4,0)) * (1-weight (pairDeg k (n,n))) *
      (H (axis (3,1)) * H (axis (2*k,0))) := by
  have hq := lf_axis (3,1) (by decide)
  have hf := lf_axis (2*k,0) (by simp; omega)
  rw [coreDeg, H_times (lf_good k n) (lf_times hq hf), H_times hq hf, H_good]

end WordCount
open WordCount

theorem standardLocFin (k : ℕ) (hk : 2 ≤ k) : LocFin (Dic.standardDeg k) := by
  intro c
  have := lf_model k hk c
  exact Finite.of_equiv {a // modelDeg k a = c}
    ((Equiv.ofBijective word word_bijective).subtypeEquiv (by
      intro a
      change modelDeg k a = c ↔ Dic.standardDeg k (word a) = c
      rw [degree_word]))

/-- Cleared identity (11) for the bidegrees of the actual standard basis. -/
theorem standardCount (k : ℕ) (hk : 2 ≤ k) :
    H (Dic.standardDeg k) *
        ((1-x^(2*k))*(1-x^4)*(1-x^(2*k-1)*y)*(1-x^3*y)*(1-x*y)) =
      Series.normalNum x y (x^(2*k)) := by
  apply WordCount.clear_den _ _ _ _ (H (axis (2*k,0))) (H (axis (4,0))) (H (axis (2*k-1,1)))
    (H (axis (3,1))) (H (axis (1,1)))
  · simpa [weight] using H_axis (2*k,0) (by simp; omega)
  · simpa [weight] using H_axis (4,0) (by decide)
  · simpa [weight] using H_axis (2*k-1,1) (by simp)
  · simpa [weight] using H_axis (3,1) (by decide)
  · simpa [weight] using H_axis (1,1) (by decide)
  have hp := lf_axis (2*k-1,1) (by simp)
  have hq := lf_axis (3,1) (by decide)
  have he := lf_axis (1,1) (by decide)
  have hh := lf_shift (lf_core k 1 hk) (2*k+2,0)
  have hz := lf_shift (lf_z k) (2*k+1,1)
  rw [← H_congr word word_bijective (degree_word k), modelDeg,
    H_sum _ _ (lf_top k hk) (lf_variants hh hz), H_sum _ _ hh hz, H_shift, H_shift,
    topDeg, H_times (lf_core k 2 hk) he, zDeg, H_times hp (lf_times hq he), H_times hq he,
    H_core k 1 hk, H_core k 2 hk, WordCount.weight_one k hk, WordCount.weight_two k hk]
  simp [weight, pow_add]

end Nakai.Count
