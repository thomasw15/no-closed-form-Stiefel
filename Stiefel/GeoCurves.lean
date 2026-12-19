import Stiefel.GeoMatrix

/-! # Curves joining Stiefel frames at constant speed -/

noncomputable section

namespace Stiefel.Active

open Matrix

variable {m r : ℕ}

/-- The parameter `L` is the squared speed in the canonical metric.
The competitor need not satisfy the geodesic equation. -/
structure JoinsAtSpeed (γ : ℝ → Mat m r) (X Y : Mat m r) (L : ℝ) : Prop where
  initial : γ 0 = X
  terminal : γ 1 = Y
  stiefel : ∀ t ∈ Set.Icc (0:ℝ) 1, (γ t)ᵀ * γ t = 1
  speed : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ d, HasDerivAt γ d t ∧ canonicalSq (γ t) d = L

/-- Minimal squared speed and uniqueness among differentiable, constant-speed
curves. Pointwise equality is asserted only on the specified interval. -/
structure UniqueMinimizer (γ : ℝ → Mat m r) (X Y : Mat m r) (L : ℝ) : Prop where
  joins : JoinsAtSpeed γ X Y L
  compare : ∀ (Z : ℝ → Mat m r) (M : ℝ), JoinsAtSpeed Z X Y M →
    L ≤ M ∧ (M = L → ∀ t ∈ Set.Icc (0:ℝ) 1, Z t = γ t)

end Stiefel.Active
