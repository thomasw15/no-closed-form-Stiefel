import Stiefel.GeoCompare
import Stiefel.GeoCurves
import Stiefel.GeoEnergy

/-!
# Local minimality and uniqueness by direct energy comparison

For the two-point solutions the speed is uniformly small when ε and s
are small. We prove the required comparison directly in the ambient
matrix space. No injectivity radius theorem is assumed.
-/

noncomputable section

namespace Stiefel.Active

open Matrix
open scoped Matrix.Norms.Frobenius

variable {m r : ℕ}

/-- A dimension-independent sufficient bound for the constant-speed
minimizing property, using the explicit geodesic and vertical equations. -/
theorem short_geodesic {X Y : Mat m r} {γ D : ℝ → Mat m r} {L : ℝ}
    (hi : γ 0 = X) (hf : γ 1 = Y) (hγ : ∀ t, (γ t)ᵀ * γ t = 1)
    (hd : ∀ t, HasDerivAt γ (D t) t)
    (hdd : ∀ t, HasDerivAt D (matrixAcceleration (γ t) (D t)) t)
    (hs : ∀ t, canonicalSq (γ t) (D t) = L)
    (ha : ∃ A : Square m, Aᵀ = -A ∧ ∀ t, (γ t)ᵀ * D t = A)
    (hsmall : L < 1/2048) : UniqueMinimizer γ X Y L := by
  refine ⟨⟨hi, hf, fun t _ => hγ t, fun t _ => ⟨D t, hd t, hs t⟩⟩, ?_⟩
  intro Z M hz
  obtain ⟨A, hskew, hA⟩ := ha
  let H := fun t => Z t - γ t
  let f := fun t => comparison (γ t) (D t) (H t) A t
  let e := fun t => ‖H t‖ ^ 2 / 32
  have h0 : f 0 = 0 := by simp [f, comparison, H, hz.initial, hi, pair_zero]
  have h1 : f 1 = 0 := by simp [f, comparison, H, hz.terminal, hf, pair_zero]
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∃ d, HasDerivAt f d t ∧ 0 ≤ e t ∧ d + e t ≤ M - L := by
    obtain ⟨V, hV, hv⟩ := hz.speed t ht
    have dh : HasDerivAt H (V - D t) t := hV.sub (hd t)
    refine ⟨_, comparison_deriv A (hd t) (hdd t) dh, by unfold e; positivity, ?_⟩
    rw [← hv, ← hs t]
    exact comparison_le (hγ t) (hz.stiefel t ht) (hA t) hskew ((hs t).trans_lt hsmall) ht
  obtain ⟨hm, he⟩ := compare_constant_speed h0 h1 hp
  refine ⟨hm, fun heq t ht => ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, hz.initial, hi]
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h', hz.terminal, hf]
  have hz0 := he heq t ⟨h, h'⟩
  simpa [e, H, sub_eq_zero] using hz0

/-- The actual real matrix path is the unique minimizing constant-speed
curve from the fixed frame to the elementary endpoint. -/
theorem MatrixCertificate.minimizes {u v g q ε s : ℝ} (h : MatrixCertificate m r u v g q ε s)
    (hs : 2 * (v ^ 2 + (g * v) ^ 2) < 1/2048) :
    UniqueMinimizer (path m r u v g q) (frame m r (1, 0)) (frame m r (endpoint ε s))
      (2 * (v ^ 2 + (g * v) ^ 2)) :=
  short_geodesic h.initial h.terminal h.stiefel h.derivative h.geodesic h.speed h.vertical hs

end Stiefel.Active
