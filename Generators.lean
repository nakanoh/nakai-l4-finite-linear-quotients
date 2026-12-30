module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Card

/-! Explicit binary dihedral substitutions and the eight relations of §§8.1–8.2. -/

@[expose] public section
namespace Nakai.Dic

/-- The three functions and the four symbols linear in the dual coordinates. -/
structure Seven (R : Type*) where
  f : R
  g : R
  h : R
  e : R
  p : R
  q : R
  z : R

section Relations
variable {R : Type*} [CommRing R]

/-- Substitution into the seven forms. The last entry is the expanded Hamiltonian
symbol of `xy(x^(2k)-y^(2k))`. -/
def forms (k : ℕ) (x y u v : R) : Seven R where
  f := x^(2*k) + y^(2*k)
  g := x^2*y^2
  h := x*y*(x^(2*k) - y^(2*k))
  e := x*u + y*v
  p := y^(2*k-1)*u - x^(2*k-1)*v
  q := x^2*y*u - x*y^2*v
  z := x*(x^(2*k) - (2*(k:R)+1)*y^(2*k))*u -
       y*((2*(k:R)+1)*x^(2*k) - y^(2*k))*v

/-- The defining equations used for the reduction in §8.2. -/
def relations (k : ℕ) (a : Seven R) : Prop :=
  let K : R := k
  let D := a.f^2 - 4*a.g^k
  let A := a.f*a.q - 2*a.g*a.p
  a.h^2 = a.g*D ∧
  a.h*a.e = A ∧
  a.h*a.z = 2*K*a.f*a.g*a.p + (a.f^2 - 4*(K+1)*a.g^k)*a.q ∧
  a.g*a.z = (K+1)*a.h*a.q - K*a.f*a.g*a.e ∧
  a.f*a.z = 2*(K+1)*a.h*a.p + (a.f^2 - 4*(K+1)*a.g^k)*a.e ∧
  a.z^2 = (a.f^2 + 4*(K^2-1)*a.g^k)*a.e^2 + 4*(K+1)*a.f*a.p*a.q
         + 4*(K^2-1)*a.g*a.p^2 - 4*(K+1)^2*a.g^(k-1)*a.q^2 ∧
  a.h*A = a.e*a.g*D ∧
  A^2 = a.e^2*a.g*D

set_option maxHeartbeats 2500000 in
/-- The relation for the quadratic extension, both identities (8) and all five
identities (9), after actual substitution, in every commutative ring. -/
theorem relations_forms (k : ℕ) (hk : 0 < k) (x y u v : R) :
    relations k (forms k x y u v) := by
  obtain _ | k := k
  · exact (Nat.lt_irrefl _ hk).elim
  have hd : 2 * (k + 1) - 1 = 2*k + 1 := by omega
  simp only [relations, forms, hd, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one,
    Nat.mul_add, Nat.mul_one, pow_add, pow_mul, mul_pow, pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Quadratic equations used to recover the two diagonal powers. -/
theorem roots_forms (k : ℕ) (x y u v : R) :
    let a := forms k x y u v
    (x^(2*k))^2 - a.f*x^(2*k) + a.g^k = 0 ∧
    (y^(2*k))^2 - a.f*y^(2*k) + a.g^k = 0 := by
  simp only [forms, mul_pow, pow_mul]
  constructor <;> ring

/-- The two determinants in the independence argument in §8.1. -/
theorem determinants_forms (k : ℕ) (hk : 0 < k) (x y u v : R) :
    let a := forms k x y u v
    let K : R := k
    let U := forms k x y (1:R) 0
    let V := forms k x y (0:R) 1
    U.p*V.q - V.p*U.q = a.h ∧
    (-2*a.g)*(a.f^2-4*(K+1)*a.g^k) - a.f*(2*K*a.f*a.g)
      = -2*(K+1)*a.g*(a.f^2-4*a.g^k) := by
  dsimp only
  constructor
  · have hd : 2 * k = (2 * k - 1) + 1 := by omega
    simp only [forms]
    rw [show x^(2*k) = x^(2*k-1)*x from pow_succ x (2*k-1) |>.symm ▸ by rw [← hd],
        show y^(2*k) = y^(2*k-1)*y from pow_succ y (2*k-1) |>.symm ▸ by rw [← hd]]
    ring
  · ring

/-- The anti-diagonal generator acts on the dual by the same matrix. -/
theorem forms_tau (k : ℕ) (hk : 0 < k) (x y u v : R) :
    forms k y (-x) v (-u) = forms k x y u v := by
  obtain _ | k := k
  · exact (Nat.lt_irrefl _ hk).elim
  have hd : 2 * (k + 1) - 1 = 2*k + 1 := by omega
  simp only [forms, hd]
  simp only [pow_add, pow_mul, neg_sq, pow_one]
  congr 1 <;> ring

end Relations

section Diagonal
variable {F : Type*} [Field F]

/-- The diagonal substitution and its inverse transpose. -/
theorem forms_sigma (k : ℕ) (hk : 0 < k) (a b : F) (hab : a*b = 1)
    (ha : a^(2*k) = 1) (x y u v : F) :
    forms k (a*x) (b*y) (b*u) (a*v) = forms k x y u v := by
  have hb : b^(2*k) = 1 := by
    have h := congrArg (fun w : F => w^(2*k)) hab
    simpa only [mul_pow, ha, one_mul, one_pow] using h
  have ha' : a^(2*k-1)*a = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), ha]
  have hb' : b^(2*k-1)*b = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hb]
  simp only [forms, mul_pow, ha, hb, one_mul]
  congr 1
  · rw [show a^2*x^2*(b^2*y^2) = (a*b)^2*(x^2*y^2) by ring, hab, one_pow, one_mul]
  · rw [show a*x*(b*y) = (a*b)*(x*y) by ring, hab, one_mul]
  · rw [show a*x*(b*u) = (a*b)*(x*u) by ring, show b*y*(a*v) = (a*b)*(y*v) by ring,
      hab, one_mul, one_mul]
  · rw [show b^(2*k-1)*y^(2*k-1)*(b*u) = (b^(2*k-1)*b)*(y^(2*k-1)*u) by ring,
      show a^(2*k-1)*x^(2*k-1)*(a*v) = (a^(2*k-1)*a)*(x^(2*k-1)*v) by ring,
      ha', hb', one_mul, one_mul]
  · calc
      _ = (a*b)^2*(x^2*y*u - x*y^2*v) := by ring
      _ = _ := by rw [hab, one_pow, one_mul]
  · calc
      _ = (a*b)*(forms k x y u v).z := by simp only [forms]; ring
      _ = _ := by rw [hab, one_mul]; rfl

end Diagonal

noncomputable section

/-- The diagonal matrices as permutations of the complex plane of dimension two. -/
def sigma (w : ℂˣ) : Equiv.Perm (ℂ × ℂ) where
  toFun p := (↑w * p.1, ↑(w⁻¹) * p.2)
  invFun p := (↑(w⁻¹) * p.1, ↑w * p.2)
  left_inv p := by simp only [← mul_assoc, Units.inv_mul, Units.mul_inv, one_mul]
  right_inv p := by simp only [← mul_assoc, Units.inv_mul, Units.mul_inv, one_mul]

/-- The generator interchanging the coordinate axes. -/
def tau : Equiv.Perm (ℂ × ℂ) where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := by simp only [neg_neg]
  right_inv p := by simp only [neg_neg]

/-- The subgroup generated by the two substitutions. -/
def group (ζ : ℂˣ) : Subgroup (Equiv.Perm (ℂ × ℂ)) :=
  Subgroup.closure {sigma ζ, tau}

theorem sigma_one : sigma 1 = 1 := by
  apply Equiv.Perm.ext
  intro p
  change (↑(1:ℂˣ) * p.1, ↑((1:ℂˣ)⁻¹) * p.2) = p
  simp

theorem sigma_mul (a b : ℂˣ) : sigma (a*b) = sigma a * sigma b := by
  apply Equiv.Perm.ext
  intro p
  change (↑(a*b) * p.1, ↑((a*b)⁻¹) * p.2) =
    (↑a * (↑b * p.1), ↑(a⁻¹) * (↑(b⁻¹) * p.2))
  simp only [mul_inv, Units.val_mul, mul_assoc]

theorem sigma_inv (a : ℂˣ) : sigma a⁻¹ = (sigma a)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← sigma_mul, mul_inv_cancel, sigma_one])).symm

theorem sigma_pow (a : ℂˣ) (n : ℕ) : sigma (a^n) = (sigma a)^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sigma_one]
  | succ n ih => rw [pow_succ, sigma_mul, ih, pow_succ]

theorem tau_sq : tau * tau = sigma (-1) := by
  apply Equiv.Perm.ext
  intro p
  change (-p.1, -p.2) = (↑(-1:ℂˣ) * p.1, ↑((-1:ℂˣ)⁻¹) * p.2)
  simp

theorem tau_sigma (a : ℂˣ) : tau * sigma a = sigma a⁻¹ * tau := by
  apply Equiv.Perm.ext
  intro p
  change (↑(a⁻¹) * p.2, -(↑a * p.1)) =
    (↑(a⁻¹) * p.2, ↑((a⁻¹)⁻¹) * (-p.1))
  simp

theorem half_turn (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    ζ^k = -1 := by
  have hs : (↑(ζ^k) : ℂ)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm, ← hζ, pow_orderOf_eq_one,
      Units.val_one]
  have hn : ζ^k ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
  apply Units.ext
  exact (sq_eq_one_iff.mp hs).resolve_left (fun h => hn (Units.ext h))

theorem tau_inv : tau⁻¹ = sigma (-1) * tau := by
  apply inv_eq_of_mul_eq_one_left
  rw [mul_assoc, tau_sq, ← sigma_mul, neg_mul_neg, one_mul, sigma_one]

/-- Before reduction modulo the order the two words have arbitrary integral exponents. -/
private def TwoWords (ζ : ℂˣ) (g : Equiv.Perm (ℂ × ℂ)) : Prop :=
  ∃ n : ℤ, g = sigma (ζ^n) ∨ g = sigma (ζ^n)*tau

private theorem left_sigma (ζ : ℂˣ) (n : ℤ) {g : Equiv.Perm (ℂ × ℂ)} (h : TwoWords ζ g) :
    TwoWords ζ (sigma (ζ^n) * g) := by
  obtain ⟨m, rfl | rfl⟩ := h
  · exact ⟨n+m, Or.inl (by rw [zpow_add, sigma_mul])⟩
  · exact ⟨n+m, Or.inr (by rw [zpow_add, sigma_mul, mul_assoc])⟩

private theorem left_tau {k : ℕ} {ζ : ℂˣ} (half : ζ^k = -1)
    {g : Equiv.Perm (ℂ × ℂ)} (h : TwoWords ζ g) : TwoWords ζ (tau*g) := by
  obtain ⟨n, rfl | rfl⟩ := h
  · exact ⟨-n, Or.inr (by rw [tau_sigma, zpow_neg])⟩
  · exact ⟨-n+(k:ℤ), Or.inl (by rw [← mul_assoc, tau_sigma, mul_assoc, tau_sq, zpow_add,
      zpow_neg, zpow_natCast, half, sigma_mul])⟩

private theorem two_words {k : ℕ} {ζ : ℂˣ} (half : ζ^k = -1)
    {g : Equiv.Perm (ℂ × ℂ)} (hg : g ∈ group ζ) : TwoWords ζ g := by
  unfold group at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, Or.inl (by rw [zpow_zero, sigma_one])⟩
  | mul_left x hx y _ ih =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simpa only [zpow_one] using left_sigma ζ 1 ih
    · rw [Set.mem_singleton_iff.mp hx]
      exact left_tau half ih
  | inv_mul_cancel x hx y _ ih =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simpa only [zpow_neg, zpow_one, sigma_inv] using left_sigma ζ (-1) ih
    · rw [Set.mem_singleton_iff.mp hx, tau_inv, mul_assoc]
      simpa only [zpow_natCast, half] using left_sigma ζ (k:ℤ) (left_tau half ih)

/-- A point permutation in the generated group has a bounded diagonal
or anti-diagonal normal form. -/
theorem group_normal (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (g : Equiv.Perm (ℂ × ℂ)) :
    g ∈ group ζ ↔ ∃ i : Fin (2*k), g = sigma (ζ^i.val) ∨ g = sigma (ζ^i.val)*tau := by
  constructor
  · intro hg
    obtain ⟨n, hn⟩ := two_words (half_turn k hk ζ hζ) hg
    have hu : n % (orderOf ζ : ℤ) < orderOf ζ := Int.emod_lt_of_pos _ (by omega)
    have hl : 0 ≤ n % (orderOf ζ : ℤ) := Int.emod_nonneg _ (by omega)
    refine ⟨⟨(n % (orderOf ζ : ℤ)).toNat, by omega⟩, ?_⟩
    have hp : ζ^((n % (orderOf ζ : ℤ)).toNat) = ζ^n := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hl, zpow_mod_orderOf]
    simpa only [hp] using hn
  · rintro ⟨i, hi⟩
    have hs : sigma ζ ∈ group ζ := Subgroup.subset_closure (by simp)
    have ht : tau ∈ group ζ := Subgroup.subset_closure (by simp)
    rw [sigma_pow] at hi
    rcases hi with rfl | rfl
    · exact (group ζ).pow_mem hs _
    · exact (group ζ).mul_mem ((group ζ).pow_mem hs _) ht

theorem sigma_injective : Function.Injective sigma := by
  intro a b h
  have v := congrArg (fun g : Equiv.Perm (ℂ × ℂ) => (g (1,0)).1) h
  change (a:ℂ) * 1 = (b:ℂ) * 1 at v
  exact Units.ext (by simpa only [mul_one] using v)

theorem sigma_ne_anti (a b : ℂˣ) : sigma a ≠ sigma b * tau := by
  intro h
  have v := congrArg (fun g : Equiv.Perm (ℂ × ℂ) => (g (1,0)).1) h
  change (a:ℂ) * 1 = (b:ℂ) * 0 at v
  exact a.ne_zero (by simpa only [mul_one, mul_zero] using v)

/-- Exact order of the generated subgroup. -/
theorem group_card (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    Nat.card (group ζ) = 4*k := by
  let word : Fin (2*k) × Bool → Equiv.Perm (ℂ × ℂ) :=
    fun p => if p.2 then sigma (ζ^p.1.val)*tau else sigma (ζ^p.1.val)
  have he : (group ζ : Set _) = Set.range word := by
    apply Set.ext
    intro g
    rw [SetLike.mem_coe, group_normal k hk ζ hζ]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨(i, false), rfl⟩
      · exact ⟨(i, true), rfl⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
  have hpow : Function.Injective (fun i : Fin (2*k) => sigma (ζ^i.val)) := by
    intro i j h
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (x := ζ) (show i.val < orderOf ζ by rw [hζ]; exact i.isLt)
      (show j.val < orderOf ζ by rw [hζ]; exact j.isLt) (sigma_injective h)
  have hw : Function.Injective word := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c
    · exact Prod.ext (hpow h) rfl
    · exact (sigma_ne_anti _ _ h).elim
    · exact (sigma_ne_anti _ _ h.symm).elim
    · exact Prod.ext (hpow (mul_right_cancel (b := tau) h)) rfl
  change Nat.card ↥(group ζ : Set (Equiv.Perm (ℂ × ℂ))) = 4*k
  rw [he, Nat.card_range_of_injective hw, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

theorem anti_sq (w : ℂˣ) : (sigma w*tau)*(sigma w*tau) = sigma (-1) := by
  rw [mul_assoc, ← mul_assoc tau, tau_sigma, mul_assoc, tau_sq, ← mul_assoc,
    ← sigma_mul, mul_inv_cancel, sigma_one, one_mul]

/-- Freeness of the generated group away from the origin. -/
theorem group_free (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (g : Equiv.Perm (ℂ × ℂ)) (hg : g ∈ group ζ)
    (p : ℂ × ℂ) (hp : p ≠ (0,0)) (hfix : g p = p) : g = 1 := by
  obtain ⟨i, rfl | rfl⟩ := (group_normal k hk ζ hζ g).mp hg
  · have h : ζ^i.val = 1 := by
      by_cases hx : p.1 = 0
      · have hy : p.2 ≠ 0 := fun he => hp (Prod.ext hx he)
        apply inv_eq_one.mp
        apply Units.ext
        exact (mul_eq_right₀ hy).mp (congrArg Prod.snd hfix)
      · apply Units.ext
        exact (mul_eq_right₀ hx).mp (congrArg Prod.fst hfix)
    rw [h, sigma_one]
  · have hs : sigma (-1) p = p := by
      rw [← anti_sq (ζ^i.val), Equiv.Perm.mul_apply, hfix, hfix]
    rw [← tau_sq] at hs
    exact (hp (Prod.ext (neg_eq_self.mp (congrArg Prod.fst hs))
      (neg_eq_self.mp (congrArg Prod.snd hs)))).elim

/-- The two generators fail to commute throughout the indicated nonabelian family. -/
theorem noncommuting_generators (k : ℕ) (hk : 2 ≤ k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k) :
    tau * sigma ζ ≠ sigma ζ * tau := by
  intro he
  rw [tau_sigma] at he
  have hinv := sigma_injective (mul_right_cancel he)
  apply pow_ne_one_of_lt_orderOf (x := ζ) (n := 2) (by omega) (by omega)
  rw [pow_two]; exact (show ζ*ζ = 1 by simpa only [hinv] using inv_mul_cancel ζ)

/-- Conjugating by the alternating form provides the dual action here. -/
def dual (g : Equiv.Perm (ℂ × ℂ)) : Equiv.Perm (ℂ × ℂ) := tau * g * tau⁻¹

theorem dual_sigma (a : ℂˣ) : dual (sigma a) = sigma a⁻¹ := by
  rw [dual, tau_sigma, mul_assoc, mul_inv_cancel, mul_one]

theorem dual_anti (a : ℂˣ) : dual (sigma a*tau) = sigma a⁻¹*tau := by
  rw [dual, ← mul_assoc, mul_assoc _ tau tau⁻¹, mul_inv_cancel, mul_one, tau_sigma]

/-- Simultaneous invariance of all seven forms under every group element. -/
theorem forms_invariant (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (g : Equiv.Perm (ℂ × ℂ)) (hg : g ∈ group ζ) (p q : ℂ × ℂ) :
    forms k (g p).1 (g p).2 (dual g q).1 (dual g q).2 =
      forms k p.1 p.2 q.1 q.2 := by
  have hs (i : Fin (2*k)) (p q : ℂ × ℂ) :
      forms k (sigma (ζ^i.val) p).1 (sigma (ζ^i.val) p).2
        (sigma ((ζ^i.val)⁻¹) q).1 (sigma ((ζ^i.val)⁻¹) q).2 =
      forms k p.1 p.2 q.1 q.2 := by
    have hw : (↑(ζ^i.val) : ℂ)^(2*k) = 1 := by
      have hr : ζ^(2*k) = 1 := by rw [← hζ, pow_orderOf_eq_one]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm, pow_mul,
        hr, one_pow, Units.val_one]
    simp only [sigma, Equiv.coe_fn_mk, inv_inv]
    exact forms_sigma k hk _ _ (Units.mul_inv _) hw _ _ _ _
  obtain ⟨i, rfl | rfl⟩ := (group_normal k hk ζ hζ g).mp hg
  · rw [dual_sigma]
    exact hs i p q
  · rw [dual_anti, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs]
    exact forms_tau k hk _ _ _ _

/-- The dual substitution preserves the point-covector pairing. -/
theorem dual_pairing (k : ℕ) (hk : 0 < k) (ζ : ℂˣ) (hζ : orderOf ζ = 2*k)
    (g : Equiv.Perm (ℂ × ℂ)) (hg : g ∈ group ζ) (p q : ℂ × ℂ) :
    (g p).1*(dual g q).1 + (g p).2*(dual g q).2 = p.1*q.1 + p.2*q.2 :=
  congrArg Seven.e (forms_invariant k hk ζ hζ g hg p q)

end
end Nakai.Dic
