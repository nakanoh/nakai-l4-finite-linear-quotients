module
public import Mathlib.Tactic.Ring

/-! Section 8.3. The four arguments are s, t, a = s^d and b = t^d.
Both powers are independent variables during elimination. -/
@[expose] public section
namespace Nakai.Series
variable {R : Type*} [CommRing R]

def normalNum (s t a : R) : R :=
  1 - a^2*s^6*t^2 + a*s^2*(1-a*s^3*t)*(1-s*t) + a*s*t*(1-a)*(1-s^4)

/-- Cleared numerator of (12). Last summand from the anti-diagonal coset. -/
def traceNum (s t a b : R) : R :=
  s^2*(1+a)*(1+s^2)*(1-t^4)*(1-b)*(1-s*t)
  - 2*s*t*(1-a*b)*(1-s^4)*(1-t^4)
  + t^2*(1+b)*(1+t^2)*(1-s^4)*(1-a)*(1-s*t)
  + (s-t)^2*(1-s^2)*(1-t^2)*(1-a)*(1-b)*(1-s*t)

def gapNum (s t a b : R) : R :=
  traceNum s t a b * (s-a*t)*(1-s^3*t) -
    2*(s-t)^2*(1-t^4)*(1-b)*s*normalNum s t a

def cancelled (s t a : R) : R := 2*(s-t)*(1-s^4)*(1-a)

def reducedDen (s t a b : R) : R :=
  (1-b)*(s-t)*(1-t^4)*(s-a*t)*(1-s*t)*(1-s^3*t)

def reducedNum (s t a b : R) : R :=
  t*(a*b*(-s^3*t^4+s^2*t^5-s^2*t+t^3)
  + a*(-s^3*t^2-s^2*t^5+s^2*t+t)
  + b*(s^4*t^3+s*t^4-s*t^2-s)+s^4*t-s*t^4)

set_option maxHeartbeats 3000000 in
theorem eliminate (s t a b : R) :
    gapNum s t a b = cancelled s t a * reducedNum s t a b := by
  unfold gapNum traceNum normalNum cancelled reducedNum
  ring

def baseNum (t : R) := t^2*(t^3+2*t^2+2*t+3)
def baseDen (t : R) := (1-t)^4*(1+t)*(1+t^2)
def corrDen (t b : R) := (1-t)^2*(1-t^2)*(1-b)

theorem specialize_den (t b : R) :
    reducedDen 1 t 1 b = baseDen t * ((1-t)*(1-b)) := by
  unfold reducedDen baseDen
  ring

theorem specialize_num (t b : R) :
    reducedNum 1 t 1 b = baseNum t * ((1-t)*(1-b)) - t*b*((1-t)^2*(1+t^2)) := by
  unfold reducedNum baseNum
  ring

theorem specialize_corr (t b : R) :
    reducedDen 1 t 1 b = corrDen t b * ((1-t)^2*(1+t^2)) := by
  unfold reducedDen corrDen
  ring

end Nakai.Series
