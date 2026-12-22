import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The standard fifth and sixth Painlevé equations

The independent variable is `t`, `u` is the dependent variable, and `v = du/dt`.
The normalizations are [DLMF 32.2.5](https://dlmf.nist.gov/32.2.E5) and
[DLMF 32.2.6](https://dlmf.nist.gov/32.2.E6).
-/

noncomputable section
namespace Stiefel.Painleve

variable {E : Type} [Field E]

def rhs5 (t u v a b c d : E) : E :=
  (1 / (2 * u) + 1 / (u - 1)) * v ^ 2 - v / t +
  (u - 1) ^ 2 / t ^ 2 * (a * u + b / u) + c * u / t + d * u * (u + 1) / (u - 1)

def rhs6 (t u v a b c d : E) : E :=
  1 / 2 * (1 / u + 1 / (u - 1) + 1 / (u - t)) * v ^ 2 -
  (1 / t + 1 / (t - 1) + 1 / (u - t)) * v +
  u * (u - 1) * (u - t) / (t ^ 2 * (t - 1) ^ 2) *
    (a + b * t / u ^ 2 + c * (t - 1) / (u - 1) ^ 2 + d * t * (t - 1) / (u - t) ^ 2)

end Stiefel.Painleve
