import Stiefel.GeoCurves
import Stiefel.Uniqueness
import Mathlib.Tactic.Positivity

/-!
# Distance, minimizing geodesics and their transported fields

On a unit time interval the length of a constant-speed curve is the speed.
We use the definition in Section 1.2 of the paper, taking the infimum of the
lengths of joining geodesics. For the constructed endpoints this infimum is
attained. The comparison theorem in fact minimizes against all differentiable
constant-speed competitors, regardless of their acceleration.
-/

noncomputable section
namespace Stiefel.Active

open Matrix Set
open scoped Matrix.Norms.Elementwise

variable {m r : ℕ}

/-- An affinely parametrized geodesic of length `L` in the canonical metric.
The equations are imposed on the time interval `[0,1]`. -/
structure Geodesic (X Y : Mat m r) (Z V : ℝ → Mat m r) (L : ℝ) : Prop where
  initial : Z 0 = X
  terminal : Z 1 = Y
  stiefel : ∀ t ∈ Icc (0 : ℝ) 1, (Z t)ᵀ * Z t = 1
  velocity : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (V t) t
  acceleration : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (matrixAcceleration (Z t) (V t)) t
  nonneg : 0 ≤ L
  speed : ∀ t ∈ Icc (0 : ℝ) 1, canonicalSq (Z t) (V t) = L ^ 2

/-- Geodesic distance between frames, used here on pairs with an
explicitly exhibited shortest geodesic. -/
def geodesicDistance (X Y : Mat m r) : ℝ :=
  sInf {L : ℝ | ∃ Z V, Geodesic X Y Z V L}

theorem Geodesic.joins {X Y : Mat m r} {Z V : ℝ → Mat m r} {L : ℝ}
    (h : Geodesic X Y Z V L) : JoinsAtSpeed Z X Y (L ^ 2) :=
  ⟨h.initial, h.terminal, h.stiefel, fun t ht ↦ ⟨V t, h.velocity t ht, h.speed t ht⟩⟩

namespace MatrixCertificate

variable {u v g q ε s : ℝ} (h : MatrixCertificate m r u v g q ε s)
include h

theorem asGeodesic :
    Geodesic (frame m r (1, 0)) (frame m r (endpoint ε s))
      (path m r u v g q) (speedVector m r u v g q) (Real.sqrt (2 * (v ^ 2 + (g * v) ^ 2))) where
  initial := h.initial
  terminal := h.terminal
  stiefel t _ := h.stiefel t
  velocity t _ := h.derivative t
  acceleration t _ := h.geodesic t
  nonneg := Real.sqrt_nonneg _
  speed t _ := (h.speed t).trans (Real.sq_sqrt (by positivity)).symm

variable (μ : UniqueMinimizer (path m r u v g q) (frame m r (1, 0))
  (frame m r (endpoint ε s)) (2 * (v ^ 2 + (g * v) ^ 2)))
include μ

theorem distance_eq :
    geodesicDistance (frame m r (1, 0)) (frame m r (endpoint ε s)) =
      Real.sqrt (2 * (v ^ 2 + (g * v) ^ 2)) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_, _, h.asGeodesic⟩, ?_⟩
  rintro L ⟨Z, V, hZ⟩
  exact Real.sqrt_le_iff.mpr ⟨hZ.nonneg, (μ.compare Z _ hZ.joins).1⟩

variable {Z V : ℝ → Mat m r}
  (hZ : Geodesic (frame m r (1, 0)) (frame m r (endpoint ε s)) Z V
    (geodesicDistance (frame m r (1, 0)) (frame m r (endpoint ε s))))
include hZ

/-- Both the minimizing geodesic and its velocity are unique. In particular,
the initial velocity and the point at time one half are forced by the endpoints. -/
theorem minimizer_eq :
    EqOn Z (path m r u v g q) (Icc 0 1) ∧ EqOn V (speedVector m r u v g q) (Icc 0 1) := by
  have he : EqOn Z (path m r u v g q) (Icc 0 1) :=
    fun _ ht ↦ (μ.compare Z _ hZ.joins).2 (by rw [h.distance_eq μ, Real.sq_sqrt (by positivity)]) _ ht
  refine ⟨he, fun t ht ↦ ?_⟩
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) t ht
  have hz := (hZ.velocity t ht).hasDerivWithinAt (s := Icc 0 1)
  have hp := (h.derivative t).hasDerivWithinAt (s := Icc 0 1)
  exact (hz.derivWithin hu).symm.trans ((hp.congr (fun _ h' ↦ he h') (he ht)).derivWithin hu)

theorem minimizing_transport {W : ℝ → Mat m r} (h0 : W 0 = reflected m r (0, 1))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W
      (canonicalParallelRhs (Z t) (V t) (W t)) (Icc 0 1) t) :
    EqOn W (field m r u v g q) (Icc 0 1) := by
  obtain ⟨hz, hv⟩ := h.minimizer_eq μ hZ
  apply h.parallel_unique h0
  intro t ht
  rw [← hz ht, ← hv ht]
  exact hw t ht

end MatrixCertificate
end Stiefel.Active
