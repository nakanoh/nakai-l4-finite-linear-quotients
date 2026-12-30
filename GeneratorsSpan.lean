module

public import Generators
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! Spanning for the binary dihedral normal form (10) and the paired monomials of §8.1. -/

@[expose] public section
namespace Nakai.Dic
noncomputable section

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Exponent order is z, h, p, q, e, g, f. -/
def mon (a : Seven R) (z h p q e g f : ℕ) : R :=
  a.z^z * a.h^h * a.p^p * a.q^q * a.e^e * a.g^g * a.f^f

/-- The three disjoint exponent classes of (10). -/
def standard (a : Seven R) : Set R :=
  {r | (∃ p q e g f, (p < 2 ∨ g < 2) ∧ r = mon a 0 0 p q e g f) ∨
       (∃ p q g f, (p = 0 ∨ g = 0) ∧ r = mon a 0 1 p q 0 g f) ∨
       (∃ p q e, r = mon a 1 0 p q e 0 0)}

private theorem scale (s : Submodule ℂ R) (c : ℕ) {x : R} (hx : x ∈ s) : (c:R)*x ∈ s := by
  simpa only [Algebra.smul_def, map_natCast] using s.smul_mem (c:ℂ) hx

private theorem halve (s : Submodule ℂ R) {x : R} (hx : 2*x ∈ s) : x ∈ s := by
  apply (s.smul_mem_iff (show (2:ℂ) ≠ 0 from two_ne_zero)).mp
  simpa only [Algebra.smul_def, map_ofNat] using hx

private theorem reduce (s : Submodule ℂ R) {a b : R} (id : a = b) (r : R)
    {v u : R} (hv : v ∈ s) (he : u = v + r*(a-b)) : u ∈ s := by
  rw [he, id, sub_self, mul_zero, add_zero]
  exact hv

variable {k : ℕ} {a : Seven R}

private theorem spanF (hr : relations k a) (p q e g f : ℕ) :
    mon a 0 0 p q e g f ∈ Submodule.span ℂ (standard a) := by
  let s := Submodule.span ℂ (standard a)
  obtain ⟨_, _, _, _, _, _, _, hA⟩ := hr
  induction p using Nat.strong_induction_on generalizing q e g f with
  | ind p ih =>
    by_cases good : p < 2 ∨ g < 2
    · exact Submodule.subset_span (Or.inl ⟨p,q,e,g,f,good,rfl⟩)
    obtain ⟨i, rfl⟩ : ∃ i, p = i+2 := ⟨p-2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, g = j+2 := ⟨g-2, by omega⟩
    apply halve s
    apply halve s
    refine reduce s hA (mon a 0 0 i q e j f)
      (s.sub_mem (s.add_mem
        (s.sub_mem (ih i (by omega) q (e+2) (j+1) (f+2))
          (scale s 4 (ih i (by omega) q (e+2) (j+1+k) f)))
        (scale s 4 (ih (i+1) (by omega) (q+1) e (j+1) (f+1))))
        (ih i (by omega) (q+2) e j (f+2))) ?_
    simp only [mon, pow_add, Nat.cast_ofNat]
    ring

private theorem spanH (hr : relations k a) (h p q e g f : ℕ) :
    mon a 0 h p q e g f ∈ Submodule.span ℂ (standard a) := by
  let s := Submodule.span ℂ (standard a)
  have ⟨hh, he, _, _, _, _, hA, _⟩ := hr
  induction h using Nat.strong_induction_on generalizing p q e g f with
  | ind h ih =>
    match h with
    | 0 => exact spanF hr p q e g f
    | h+2 =>
      refine reduce s hh (mon a 0 h p q e g f)
        (s.sub_mem (ih h (by omega) p q e (g+1) (f+2))
          (scale s 4 (ih h (by omega) p q e (g+1+k) f))) ?_
      simp only [mon, pow_add, Nat.cast_ofNat]
      ring
    | 1 =>
      cases e with
      | succ e =>
        refine reduce s he (mon a 0 0 p q e g f)
          (s.sub_mem (spanF hr p (q+1) e g (f+1))
            (scale s 2 (spanF hr (p+1) q e (g+1) f))) ?_
        simp only [mon, pow_succ, Nat.cast_ofNat]
        ring
      | zero =>
        clear ih
        induction p generalizing q g f with
        | zero => exact Submodule.subset_span (Or.inr (Or.inl ⟨0,q,g,f,Or.inl rfl,rfl⟩))
        | succ p ih =>
          cases g with
          | zero => exact Submodule.subset_span (Or.inr (Or.inl ⟨p+1,q,0,f,Or.inr rfl,rfl⟩))
          | succ g =>
            apply halve s
            refine reduce s hA (-mon a 0 0 p q 0 g f)
              (s.add_mem (s.sub_mem (ih (q+1) g (f+1)) (spanF hr p q 1 (g+1) (f+2)))
                (scale s 4 (spanF hr p q 1 (g+1+k) f))) ?_
            simp only [mon, pow_add, pow_succ, Nat.cast_ofNat]
            ring

set_option maxHeartbeats 900000 in
/-- Every monomial reduces to a complex linear combination of the three
families in (10). The outer induction reduces the exponent of z. -/
theorem span_monomial (hr : relations k a) (z h p q e g f : ℕ) :
    mon a z h p q e g f ∈ Submodule.span ℂ (standard a) := by
  let s := Submodule.span ℂ (standard a)
  have ⟨_, _, hz, gz, fz, zz, _, _⟩ := hr
  induction z using Nat.strong_induction_on generalizing h p q e g f with
  | ind z ih =>
    match z with
    | 0 => exact spanH hr h p q e g f
    | z+2 =>
      have ih' := ih z (by omega) h
      refine reduce s zz (mon a z h p q e g f)
        (s.sub_mem (s.add_mem (s.add_mem
          (s.add_mem (ih' p q (e+2) g (f+2))
            (scale s 4 (s.sub_mem (scale s (k^2) (ih' p q (e+2) (g+k) f))
              (ih' p q (e+2) (g+k) f))))
          (scale s (4*(k+1)) (ih' (p+1) (q+1) e g (f+1))))
          (scale s 4 (s.sub_mem (scale s (k^2) (ih' (p+2) q e (g+1) f))
            (ih' (p+2) q e (g+1) f))))
          (scale s (4*(k+1)^2) (ih' p (q+2) e (g+(k-1)) f))) ?_
      simp only [mon, pow_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      ring
    | 1 =>
      match h, g, f with
      | h+1, g, f =>
        refine reduce s hz (mon a 0 h p q e g f)
          (s.sub_mem (s.add_mem
            (scale s (2*k) (spanH hr h (p+1) q e (g+1) (f+1)))
            (spanH hr h p (q+1) e g (f+2)))
            (scale s (4*(k+1)) (spanH hr h p (q+1) e (g+k) f))) ?_
        simp only [mon, pow_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      | 0, g+1, f =>
        refine reduce s gz (mon a 0 0 p q e g f)
          (s.sub_mem (scale s (k+1) (spanH hr 1 p (q+1) e g f))
            (scale s k (spanF hr p q (e+1) (g+1) (f+1)))) ?_
        simp only [mon, pow_add, Nat.cast_add, Nat.cast_one]
        ring
      | 0, 0, f+1 =>
        refine reduce s fz (mon a 0 0 p q e 0 f)
          (s.sub_mem (s.add_mem (scale s (2*(k+1)) (spanH hr 1 (p+1) q e 0 f))
            (spanF hr p q (e+1) 0 (f+2)))
            (scale s (4*(k+1)) (spanF hr p q (e+1) k f))) ?_
        simp only [mon, pow_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      | 0, 0, 0 =>
        exact Submodule.subset_span (Or.inr (Or.inr ⟨p,q,e,rfl⟩))

/-- The algebra generated by the three base functions and the four symbols. -/
def generated (a : Seven R) : Subalgebra ℂ R :=
  Algebra.adjoin ℂ {a.z, a.h, a.p, a.q, a.e, a.g, a.f}

omit [Algebra ℂ R] in
private theorem closure_words {r : R}
    (hr : r ∈ Submonoid.closure {a.z, a.h, a.p, a.q, a.e, a.g, a.f}) :
    ∃ z h p q e g f, r = mon a z h p q e g f := by
  induction hr using Submonoid.closure_induction with
  | one => exact ⟨0,0,0,0,0,0,0,by simp [mon]⟩
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1,0,0,0,0,0,0,by simp [mon]⟩
    · exact ⟨0,1,0,0,0,0,0,by simp [mon]⟩
    · exact ⟨0,0,1,0,0,0,0,by simp [mon]⟩
    · exact ⟨0,0,0,1,0,0,0,by simp [mon]⟩
    · exact ⟨0,0,0,0,1,0,0,by simp [mon]⟩
    · exact ⟨0,0,0,0,0,1,0,by simp [mon]⟩
    · exact ⟨0,0,0,0,0,0,1,by simp [mon]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z,h,p,q,e,g,f,rfl⟩ := hx
    obtain ⟨Z,H,P,Q,E,G,F,rfl⟩ := hy
    exact ⟨z+Z,h+H,p+P,q+Q,e+E,g+G,f+F,by simp only [mon, pow_add]; ring⟩

private theorem generated_words (a : Seven R) (z h p q e g f : ℕ) :
    mon a z h p q e g f ∈ generated a := by
  unfold mon generated
  repeat' apply Subalgebra.mul_mem
  all_goals exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _

/-- Spanning in (10). No algebraic independence is needed for this direction. -/
theorem span_standard (hr : relations k a) :
    (generated a).toSubmodule = Submodule.span ℂ (standard a) := by
  apply le_antisymm
  · unfold generated
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro r hr0
    obtain ⟨z,h,p,q,e,g,f,rfl⟩ := closure_words hr0
    exact span_monomial hr z h p q e g f
  · rw [Submodule.span_le]
    intro r hr0
    rcases hr0 with ⟨p,q,e,g,f,_,rfl⟩ | ⟨p,q,g,f,_,rfl⟩ | ⟨p,q,e,rfl⟩ <;>
      exact generated_words a _ _ _ _ _ _ _

/-- In particular the normal forms span the algebra of the actual seven generators. -/
theorem span_standard_forms (k : ℕ) (hk : 0 < k) (x y u v : R) :
    (generated (forms k x y u v)).toSubmodule =
      Submodule.span ℂ (standard (forms k x y u v)) :=
  span_standard (relations_forms k hk x y u v)

end
end Nakai.Dic
namespace Nakai.Dic
noncomputable section

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Base algebra of the two parameters in §8.1. -/
def base (k : ℕ) (x y : R) : Subalgebra ℂ R :=
  Algebra.adjoin ℂ {x^(2*k)+y^(2*k), x^2*y^2}

variable {k : ℕ} {x y : R}

private theorem byBase (M : Submodule (base k x y) R) {a b : R}
    (ha : a ∈ base k x y) (hb : b ∈ M) : a*b ∈ M :=
  M.smul_mem (⟨a,ha⟩ : base k x y) hb

private theorem byNat (M : Submodule (base k x y) R) (c : ℕ) {b : R}
    (hb : b ∈ M) : (c:R)*b ∈ M := by
  simpa only [Algebra.smul_def, map_natCast] using M.smul_of_tower_mem (c:ℂ) hb

private theorem paramF (k : ℕ) (x y : R) : x^(2*k)+y^(2*k) ∈ base k x y :=
  Algebra.subset_adjoin (by simp)

private theorem paramG (k : ℕ) (x y : R) : x^2*y^2 ∈ base k x y :=
  Algebra.subset_adjoin (by simp)

private theorem recur (M : Submodule (base k x y) R) (X Y w t : R)
    (hf : X+Y ∈ base k x y) (hg : X*Y ∈ base k x y)
    (h0 : w+t ∈ M) (h1 : X*w+Y*t ∈ M) (n : ℕ) :
    X^n*w + Y^n*t ∈ M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa only [pow_zero, one_mul] using h0
    | 1 => simpa only [pow_one] using h1
    | n+2 =>
      have he : X^(n+2)*w + Y^(n+2)*t =
          (X+Y)*(X^(n+1)*w + Y^(n+1)*t) - X*Y*(X^n*w + Y^n*t) := by ring
      rw [he]
      exact M.sub_mem (byBase M hf (ih (n+1) (by omega))) (byBase M hg (ih n (by omega)))

private theorem common (M : Submodule (base k x y) R) (w t : R)
    (h0 : w+t ∈ M) (h1 : x*y*(w-t) ∈ M) (b : ℕ) :
    (x*y)^b*w + (-(x*y))^b*t ∈ M := by
  refine recur M _ _ _ _ ?_ ?_ h0 ?_ b
  · rw [add_neg_cancel]; exact (base k x y).zero_mem
  · rw [mul_neg, ← pow_two, mul_pow]; exact (base k x y).neg_mem (paramG k x y)
  · rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact h1

/-- Paired recurrence, first in the exponent difference, then in the common exponent. -/
private theorem paired (M : Submodule (base k x y) R) (X Y w t : R)
    (hf : X+Y ∈ base k x y) (hg : X*Y ∈ base k x y)
    (h0 : w+t ∈ M) (h1 : X*w+Y*t ∈ M)
    (j0 : x*y*(w-t) ∈ M) (j1 : x*y*(X*w-Y*t) ∈ M) (n b : ℕ) :
    (x*y)^b*(X^n*w) + (-(x*y))^b*(Y^n*t) ∈ M := by
  apply common M _ _ (recur M X Y w t hf hg h0 h1 n)
  have h := recur M X Y (x*y*w) (-(x*y*t)) hf hg
    (by rw [← sub_eq_add_neg, ← mul_sub]; exact j0)
    (by rw [show X*(x*y*w) + Y* -(x*y*t) = x*y*(X*w-Y*t) by ring]; exact j1) n
  rw [show x*y*(X^n*w-Y^n*t) = X^n*(x*y*w) + Y^n* -(x*y*t) by ring]
  exact h

private theorem paramXY (k : ℕ) (x y : R) : x^(2*k)*y^(2*k) ∈ base k x y := by
  rw [pow_mul, pow_mul y, ← mul_pow]
  exact (base k x y).pow_mem (paramG k x y) k

/-- Spanning of every diagonal-weight-zero pair averaged under the swap,
over the two parameters, by 1 and h. -/
theorem scalar_pairs (k a b : ℕ) (hab : a ≡ b [MOD 2*k]) (x y : R) :
    x^a*y^b + y^a*(-x)^b ∈ Submodule.span (base k x y) ({1, x*y*(x^(2*k)-y^(2*k))} : Set R) := by
  let M := Submodule.span (base k x y) ({1, x*y*(x^(2*k)-y^(2*k))} : Set R)
  have ho : 1 ∈ M := Submodule.subset_span (by simp)
  have hh : x*y*(x^(2*k)-y^(2*k)) ∈ M := Submodule.subset_span (by simp)
  have hs : x^(2*k)+y^(2*k) ∈ M := by simpa only [mul_one] using byBase M (paramF k x y) ho
  by_cases h : b ≤ a
  · obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' h).mp hab.symm
    have he : a = b + 2*k*n := by omega
    have hp := paired M _ _ 1 1 (paramF k x y) (paramXY k x y) (M.add_mem ho ho)
      (by simpa only [mul_one] using hs) (by simp)
      (by simpa only [mul_one] using hh) n b
    rw [he, show x^(b+2*k*n)*y^b + y^(b+2*k*n)*(-x)^b =
        (x*y)^b*((x^(2*k))^n*1) + (-(x*y))^b*((y^(2*k))^n*1) by
      rw [show -(x*y) = -x*y by ring, mul_pow, mul_pow]; ring]
    exact hp
  · obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' (Nat.le_of_not_ge h)).mp hab
    have he : b = a + 2*k*n := by omega
    have hp := paired M (y^(2*k)) (x^(2*k)) 1 1
      (by rw [add_comm]; exact paramF k x y) (by rw [mul_comm]; exact paramXY k x y)
      (M.add_mem ho ho) (by rw [mul_one, mul_one, add_comm]; exact hs) (by simp)
      (by rw [mul_one, mul_one, ← neg_sub, mul_neg]; exact M.neg_mem hh) n a
    rw [he, show x^a*y^(a+2*k*n) + y^a*(-x)^(a+2*k*n) =
        (x*y)^a*((y^(2*k))^n*1) + (-(x*y))^a*((x^(2*k))^n*1) by
      rw [show -(x*y) = -x*y by ring, mul_pow, mul_pow, pow_add (-x), pow_mul (-x),
        pow_mul (-x), neg_sq]; ring]
    exact hp

private theorem divNat (M : Submodule (base k x y) R) (c : ℕ) (hc : c ≠ 0) {b : R}
    (hb : (c:R)*b ∈ M) : b ∈ M := by
  apply (M.smul_mem_iff (show (c:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hc)).mp
  simpa only [Algebra.smul_def, map_natCast] using hb

set_option maxHeartbeats 1100000 in
/-- All paired linear monomials of the required weight lie in the module generated
by e, p, q and z over the two parameters. -/
theorem field_pairs (k : ℕ) (hk : 0 < k) (a b : ℕ) (hab : a ≡ b+1 [MOD 2*k])
    (x y u v : R) :
    let t := forms k x y u v
    x^a*y^b*u + y^a*(-x)^b*v ∈
      Submodule.span (base k x y) ({t.e, t.p, t.q, t.z} : Set R) := by
  let t := forms k x y u v
  let M := Submodule.span (base k x y) ({t.e, t.p, t.q, t.z} : Set R)
  have ee : t.e ∈ M := Submodule.subset_span (by simp)
  have pp : t.p ∈ M := Submodule.subset_span (by simp)
  have qq : t.q ∈ M := Submodule.subset_span (by simp)
  have zz : t.z ∈ M := Submodule.subset_span (by simp)
  have fe := byBase M (paramF k x y) ee
  have hd : 2*k-1+1 = 2*k := by omega
  have fix (r : R) : r^(2*k-1)*r = r^(2*k) := by rw [← pow_succ, hd]
  have swap : x*y*(y^(2*k-1)*u + x^(2*k-1)*v) ∈ M := by
    apply divNat M (2*k+2) (by omega)
    rw [show ((↑(2*k+2:ℕ)):R)*(x*y*(y^(2*k-1)*u + x^(2*k-1)*v)) =
        (x^(2*k)+y^(2*k))*t.e - t.z by
      simp only [t, forms, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [← fix x, ← fix y]
      ring]
    exact M.sub_mem fe zz
  by_cases h : b+1 ≤ a
  · obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' h).mp hab.symm
    have he : a = b+1 + 2*k*n := by omega
    have h1 : x^(2*k)*(x*u)+y^(2*k)*(y*v) ∈ M := by
      rw [show x^(2*k)*(x*u)+y^(2*k)*(y*v) =
          (x^(2*k)+y^(2*k))*t.e - x*y*(y^(2*k-1)*u + x^(2*k-1)*v) by
        simp only [t, forms]; rw [← fix x, ← fix y]; ring]
      exact M.sub_mem fe swap
    have j1 : x*y*(x^(2*k)*(x*u)-y^(2*k)*(y*v)) ∈ M := by
      rw [show x*y*(x^(2*k)*(x*u)-y^(2*k)*(y*v)) =
          (x^(2*k)+y^(2*k))*t.q - x^2*y^2*t.p by
        simp only [t, forms]; rw [← fix x, ← fix y]; ring]
      exact M.sub_mem (byBase M (paramF k x y) qq) (byBase M (paramG k x y) pp)
    have hp := paired M _ _ (x*u) (y*v) (paramF k x y) (paramXY k x y) ee h1
      (by rw [show x*y*(x*u-y*v) = t.q by simp only [t, forms]; ring]; exact qq) j1 n b
    change x^a*y^b*u + y^a*(-x)^b*v ∈ M
    rw [he, show x^(b+1+2*k*n)*y^b*u + y^(b+1+2*k*n)*(-x)^b*v =
        (x*y)^b*((x^(2*k))^n*(x*u)) + (-(x*y))^b*((y^(2*k))^n*(y*v)) by
      rw [show -(x*y) = -x*y by ring, mul_pow, mul_pow]; ring]
    exact hp
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (Nat.le_of_not_ge h)).mp hab
    obtain _ | n := m
    · simp only [Nat.mul_zero] at hm; omega
    rw [Nat.mul_succ] at hm
    have he : b = a+(2*k-1)+2*k*n := by omega
    let w := y^(2*k-1)*u
    let l := -(x^(2*k-1)*v)
    have h1 : y^(2*k)*w+x^(2*k)*l ∈ M := by
      rw [show y^(2*k)*w+x^(2*k)*l = (x^(2*k)+y^(2*k))*t.p - (x^2*y^2)^(k-1)*t.q by
        obtain _ | k := k
        · exact (Nat.lt_irrefl _ hk).elim
        have hd' : 2*(k+1)-1 = 2*k+1 := by omega
        simp only [w, l, t, forms, hd', Nat.add_sub_cancel]
        simp only [Nat.mul_add, Nat.mul_one, pow_add, pow_mul, mul_pow]; ring]
      exact M.sub_mem (byBase M (paramF k x y) pp)
        (byBase M ((base k x y).pow_mem (paramG k x y) (k-1)) qq)
    have j1 : x*y*(y^(2*k)*w - x^(2*k)*l) ∈ M := by
      rw [show x*y*(y^(2*k)*w - x^(2*k)*l) =
          (x^(2*k)+y^(2*k))*(x*y*(y^(2*k-1)*u + x^(2*k-1)*v)) -
          (x^(2*k)*y^(2*k))*t.e by
        simp only [w, l, t, forms]; rw [← fix x, ← fix y]; ring]
      exact M.sub_mem (byBase M (paramF k x y) swap) (byBase M (paramXY k x y) ee)
    have hp := paired M (y^(2*k)) (x^(2*k)) w l
      (by rw [add_comm]; exact paramF k x y) (by rw [mul_comm]; exact paramXY k x y)
      (by rw [show w+l = t.p from (sub_eq_add_neg _ _).symm]; exact pp) h1
      (by simp only [w, l, sub_neg_eq_add]; exact swap) j1 n a
    have hn : (-x)^(2*k-1) = -(x^(2*k-1)) := by
      obtain _ | k := k
      · exact (Nat.lt_irrefl _ hk).elim
      rw [show 2*(k+1)-1 = 2*k+1 by omega, pow_succ, pow_succ, pow_mul, neg_sq, mul_neg,
        ← pow_mul]
    change x^a*y^b*u + y^a*(-x)^b*v ∈ M
    rw [he, show x^a*y^(a+(2*k-1)+2*k*n)*u + y^a*(-x)^(a+(2*k-1)+2*k*n)*v =
        (x*y)^a*((y^(2*k))^n*w) + (-(x*y))^a*((x^(2*k))^n*l) by
      rw [show -(x*y) = -x*y by ring, mul_pow, mul_pow, pow_add (-x), pow_add (-x), hn,
        pow_mul (-x), pow_mul (-x), neg_sq]
      unfold w l
      ring]
    exact hp

end
end Nakai.Dic
