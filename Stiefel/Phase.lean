import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Field.Basic

/-!
# Differential identities of the witness

The exponential variables are x = exp(i u), f = exp(i v), z = exp(i s).
The additive variables are a = i u, b = i v and r = i s.
-/

namespace Stiefel
variable {E : Type*} [Field E]

/-- The inverse equation and the two logarithmic derivative identities. -/
structure Phase (D : Derivation ℤ E E) where
  x : E
  f : E
  a : E
  b : E
  g : E
  c : E
  r : E
  i : E
  z : E
  x_ne : x ≠ 0
  f_ne : f ≠ 0
  fdiff : f - f⁻¹ ≠ 0
  c_ne : c ≠ 0
  c_sq : c ^ 2 ≠ 1
  dc : D c = 0
  di : D i = 0
  i_ne : i ≠ 0
  dr : D r = i
  dx : D x ≠ 0
  dg : D g ≠ 0
  curve : f + f⁻¹ = c * (x + x⁻¹)
  slope : g * (f - f⁻¹) = c * (x - x⁻¹)
  inverse : r = a + g * b
  logx : D a = D x / x
  logf : D b = D f / f

/-- The four observables in (3.1), in the differential field of the witness. -/
structure Outputs {D : Derivation ℤ E E} (p : Phase D) where
  velocity : E
  midpoint : E
  distance : E
  transport : E
  initial : velocity = 2 * p.i * (p.r - p.a)
  energy : D (distance ^ 2) = -2 * velocity
  finalEntry : 2 * transport = p.c * (p.x + p.x⁻¹)
  midEq : (4 * p.c * midpoint ^ 2 - (1 - p.c ^ 2) * p.z) * p.x ^ 2 +
      (8 * midpoint ^ 2 - 2 * (1 - p.c ^ 2)) * p.x +
      (4 * p.c * midpoint ^ 2 - (1 - p.c ^ 2) * p.z⁻¹) = 0
  leading : 4 * p.c * midpoint ^ 2 - (1 - p.c ^ 2) * p.z ≠ 0

end Stiefel
