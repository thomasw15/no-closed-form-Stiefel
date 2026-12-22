import Stiefel.PainleveHighRHS
import Mathlib.RingTheory.Derivation.Basic

/-!
# Coordinate charts for movable singularities of V and VI

Near a simple boundary, put `z = (v² + F)/x`. In the regularized equations
the derivative of `z` is linear in `z`, with coefficients affine in `v`.
The double boundary of V at `u = 1` needs two correction terms in the
numerator. These formulas work even when the leading parameters vanish.
-/

noncomputable section
namespace Stiefel.Painleve.High

variable {E : Type} [Field E] [CharZero E] {t u v x a b c d : E}

def simple (x v F A B C : E) : E :=
  (1 / 2 + A * x) * ((v ^ 2 + F) / x) + B * v + x * C

def double (x v F p q C : E) : E :=
  x * (1 + (1 / (2 * (x + 1))) * x) * ((v ^ 2 + F + p * x * v + q * x) / x ^ 2) +
    (-p / 2 - p * x / (2 * (x + 1))) * v - q / 2 + x ^ 2 * C

theorem simple_deriv (D : Derivation ℤ E E) {F A B C W : E}
    (hx : x ≠ 0) (dx : D x = v) (dv : D v = simple x v F A B C)
    (df : D F = 2 * B * F + x * W) :
    let z := (v ^ 2 + F) / x
    D z = (2 * A * v + 2 * B) * z + (2 * C * v + W) := by
  dsimp only
  rw [D.leibniz_div, map_add, sq v, D.leibniz, dv, dx, df, simple]
  simp only [smul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem double_deriv (D : Derivation ℤ E E) {F p q C : E}
    (hx : x ≠ 0) (hy : x + 1 ≠ 0) (dx : D x = v) (dv : D v = double x v F p q C)
    (df : D F = 0) (dp : D p = p ^ 2 / 2) (dq : D q = p * q / 2 - p * F) :
    let z := (v ^ 2 + F + p * x * v + q * x) / x ^ 2
    let A := 1 / (2 * (x + 1))
    D z = (2 * A * v + p * (1 - A * x)) * z +
      ((2 * C + A * p ^ 2) * v + p * (x * C + 2 * A * (q - F))) := by
  dsimp only
  rw [D.leibniz_div]
  simp only [sq, map_add, D.leibniz, smul_eq_mul, dx, dv, df, dp, dq, double]
  field_simp
  ring

theorem five_zero (a b c d v : E) (ht : t ≠ 0) (hu : u ≠ 0) (h1 : u - 1 ≠ 0) :
    rhs5 t u v a b c d =
    simple u v (2 * b / t ^ 2) (1 / (u - 1)) (-1 / t)
      ((a * (u - 1) ^ 2 + b * (1 - 2 / (u - 1))) / t ^ 2 +
        c / t + d * (u + 1) / (u - 1)) := by
  unfold rhs5 simple
  field_simp
  ring

theorem five_one (a b c d v : E) (ht : t ≠ 0) (hx : x ≠ 0) (h1 : x + 1 ≠ 0) :
    rhs5 t (x + 1) v a b c d =
    double x v (2 * d) (-2 / t) (2 * c / t + 4 * d)
      ((a * (x + 1) + b / (x + 1)) / t ^ 2 + (c / t + d) / (x + 1)) := by
  unfold rhs5 double
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem five_inv (a b c d v : E) (ht : t ≠ 0) (hu : u ≠ 0) (h1 : u - 1 ≠ 0) :
    2 * v ^ 2 / u ^ 3 - rhs5 t u v a b c d / u ^ 2 =
      rhs5 t u⁻¹ (-v / u ^ 2) (-b) (-a) (-c) d := by
  have e : u⁻¹ - 1 = -(u - 1) / u := by field_simp; ring
  unfold rhs5
  rw [e]
  field_simp
  ring

set_option maxHeartbeats 1500000

theorem six_zero (a b c d v : E) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (hu : u ≠ 0) (h1 : u - 1 ≠ 0) (hut : u - t ≠ 0) :
    rhs6 t u v a b c d =
    simple u v (2 * b / (t - 1) ^ 2) ((1 / (u - 1) + 1 / (u - t)) / 2)
      (-(1 / t + 1 / (t - 1) + 1 / (u - t)))
      ((a * (u - 1) * (u - t) + b * t * (1 - t / (u - 1) - 1 / (u - t)) +
        c * (t - 1) * (u - t) / (u - 1) +
        d * t * (t - 1) * (u - 1) / (u - t)) / (t ^ 2 * (t - 1) ^ 2)) := by
  unfold rhs6 simple
  field_simp
  ring

theorem six_one (a b c d v : E) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (hu : u ≠ 0) (h1 : u - 1 ≠ 0) (hut : u - t ≠ 0) :
    rhs6 t u v a b c d =
    simple (u - 1) v (-2 * c / t ^ 2) ((1 / u + 1 / (u - t)) / 2)
      (-(1 / t + 1 / (t - 1) + 1 / (u - t)))
      ((a * u * (u - t) + b * t * (u - t) / u +
        c * (t - 1) * (1 + (1 - t) / u + 1 / (u - t)) +
        d * t * (t - 1) * u / (u - t)) / (t ^ 2 * (t - 1) ^ 2)) := by
  unfold rhs6 simple
  field_simp
  ring

theorem six_moving (a b c d v : E) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (hu : u ≠ 0) (h1 : u - 1 ≠ 0) (hut : u - t ≠ 0) :
    rhs6 t u v a b c d =
    simple (u - t) (v - 1) (2 * d - 1) ((1 / u + 1 / (u - 1)) / 2)
      (1 / u + 1 / (u - 1) - (1 / t + 1 / (t - 1)))
      ((a * u * (u - 1) + b * t * (u - 1) / u + c * (t - 1) * u / (u - 1)) /
        (t ^ 2 * (t - 1) ^ 2) + (d - 1) * (1 / (t * u) + 1 / ((t - 1) * (u - 1))) +
        d / (t * (t - 1))) := by
  unfold rhs6 simple
  field_simp
  ring

theorem six_inv (a b c d v : E) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (hu : u ≠ 0) (h1 : u - 1 ≠ 0) (hut : u - t ≠ 0) :
    let x := u⁻¹
    2 * v ^ 2 / u ^ 3 - rhs6 t u v a b c d / u ^ 2 =
    simple x (-v / u ^ 2) (-2 * a / (t ^ 2 * (t - 1) ^ 2))
      (-(1 / (1 - x) + t / (1 - t * x)) / 2)
      (-(1 / t + 1 / (t - 1) + x / (1 - t * x)))
      ((a * (-t - 1 / (1 - x) - t ^ 2 / (1 - t * x)) -
        b * t * (1 - x) * (1 - t * x) - c * (t - 1) * (1 - t * x) / (1 - x) -
        d * t * (t - 1) * (1 - x) / (1 - t * x)) / (t ^ 2 * (t - 1) ^ 2)) := by
  dsimp only
  have e1 : 1 - u⁻¹ = (u - 1) / u := by field_simp
  have e2 : 1 - t * u⁻¹ = (u - t) / u := by field_simp
  unfold rhs6 simple
  rw [e1, e2]
  field_simp
  ring

end Stiefel.Painleve.High
