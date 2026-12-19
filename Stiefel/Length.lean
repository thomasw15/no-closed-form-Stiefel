import Stiefel.Distance
import Stiefel.GeoMinimal
import Stiefel.Clock

/-!
# Length comparison for curves with variable speed

A clock obtained by regularizing arclength makes the competitor's speed
uniformly bounded by any number above its length. The pointwise energy
comparison then gives the same lower bound as for constant-speed curves.
This also covers curves whose velocity vanishes at some times.
-/

noncomputable section
namespace Stiefel.Active

open Matrix Set
open scoped Matrix.Norms.Frobenius

variable {m r : ℕ}

/-- A continuously differentiable joining curve with its velocity. -/
structure JoiningCurve (X Y : Mat m r) (Z V : ℝ → Mat m r) : Prop where
  initial : Z 0 = X
  terminal : Z 1 = Y
  stiefel : ∀ t ∈ Icc (0 : ℝ) 1, (Z t)ᵀ * Z t = 1
  derivative : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (V t) t
  continuous : ContinuousOn V (Icc 0 1)

/-- Integral of the canonical speed along a curve with the given velocity. -/
def canonicalLength (Z V : ℝ → Mat m r) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (canonicalSq (Z t) (V t))

variable {X Y : Mat m r} {Z V : ℝ → Mat m r} {L : ℝ}

theorem Geodesic.asCurve (h : Geodesic X Y Z V L) : JoiningCurve X Y Z V where
  initial := h.initial
  terminal := h.terminal
  stiefel := h.stiefel
  derivative := h.velocity
  continuous t ht := (h.acceleration t ht).continuousAt.continuousWithinAt

theorem Geodesic.length_eq (h : Geodesic X Y Z V L) : canonicalLength Z V = L := by
  calc
    _ = ∫ _t in (0 : ℝ)..1, L := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      exact (congrArg Real.sqrt (h.speed t ht)).trans (Real.sqrt_sq h.nonneg)
    _ = L := by simp

private lemma continuous_canonical :
    Continuous (fun p : Mat m r × Mat m r ↦ canonicalSq p.1 p.2) := by
  have hx : Continuous (fun p : Mat m r × Mat m r ↦ p.1) := continuous_fst
  have hv : Continuous (fun p : Mat m r × Mat m r ↦ p.2) := continuous_snd
  have ha := hx.matrix_transpose.matrix_mul hv
  exact (hv.matrix_transpose.matrix_mul hv).matrix_trace.sub
    ((continuous_const (y := (1 / 2 : ℝ))).mul (ha.matrix_transpose.matrix_mul ha).matrix_trace)

private lemma scale_speed (Z W : Mat m r) (c : ℝ) :
    canonicalSq Z (c • W) = c ^ 2 * canonicalSq Z W := by
  simp only [canonicalSq, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  ring

namespace MatrixCertificate

variable {u v g q ε s : ℝ} (h : MatrixCertificate m r u v g q ε s)
  (hs : 2 * (v ^ 2 + (g * v) ^ 2) < 1 / 2048)
include h hs

private theorem bounded_speed (M : ℝ) (hi : Z 0 = frame m r (1, 0))
    (hf : Z 1 = frame m r (endpoint ε s))
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, (Z t)ᵀ * Z t = 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivAt Z d t ∧ canonicalSq (Z t) d ≤ M ^ 2) :
    2 * (v ^ 2 + (g * v) ^ 2) ≤ M ^ 2 := by
  obtain ⟨A, hskew, hA⟩ := h.vertical
  let γ := path m r u v g q
  let D := speedVector m r u v g q
  let H := fun t ↦ Z t - γ t
  let f := fun t ↦ comparison (γ t) (D t) (H t) A t
  let e := fun t ↦ ‖H t‖ ^ 2 / 32
  have h0 : f 0 = 0 := by simp [f, comparison, H, γ, hi, h.initial, pair_zero]
  have h1 : f 1 = 0 := by simp [f, comparison, H, γ, hf, h.terminal, pair_zero]
  apply (compare_constant_speed (e := e) h0 h1 _).1
  intro t ht
  obtain ⟨W, hW, hsW⟩ := hd t ht
  have dh : HasDerivAt H (W - D t) t := hW.sub (h.derivative t)
  refine ⟨_, comparison_deriv A (h.derivative t) (h.geodesic t) dh, by unfold e; positivity, ?_⟩
  exact (comparison_le (V := W) (h.stiefel t) (hZ t ht) (hA t) hskew
    ((h.speed t).trans_lt hs) ht).trans (sub_le_sub hsW (h.speed t).ge)

/-- Every continuously differentiable joining curve, including one with
stationary points or varying speed, has length at least the geodesic distance. -/
theorem length_le
    (hz : JoiningCurve (frame m r (1, 0)) (frame m r (endpoint ε s)) Z V) :
    geodesicDistance (frame m r (1, 0)) (frame m r (endpoint ε s)) ≤ canonicalLength Z V := by
  rw [h.distance_eq (h.minimizes hs)]
  by_contra! hlt
  obtain ⟨M, hM, hshort⟩ := exists_between hlt
  let w := fun t ↦ Real.sqrt (canonicalSq (Z t) (V t))
  have hc : ContinuousOn Z (Icc 0 1) :=
    fun t ht ↦ (hz.derivative t ht).continuousAt.continuousWithinAt
  have hw : ContinuousOn w (Icc 0 1) :=
    (continuous_canonical.comp_continuousOn (hc.prodMk hz.continuous)).sqrt
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun _ _ ↦ Real.sqrt_nonneg _
  have hpos : 0 ≤ M := (intervalIntegral.integral_nonneg zero_le_one hn).trans hM.le
  obtain ⟨σ, h0, h1, hσ, hd⟩ := normalized_clock hw hn hM
  apply hshort.not_ge
  apply Real.sqrt_le_iff.mpr
  refine ⟨hpos, h.bounded_speed hs (Z := Z ∘ σ) M ?_ ?_ ?_ ?_⟩
  · exact (congrArg Z h0).trans hz.initial
  · exact (congrArg Z h1).trans hz.terminal
  · exact fun t ht ↦ hz.stiefel _ (hσ t ht)
  · intro t ht
    obtain ⟨d, hdσ, hdp, hb⟩ := hd t ht
    have hu := hσ t ht
    refine ⟨_, (hz.derivative _ hu).scomp t hdσ, ?_⟩
    have he : 0 ≤ canonicalSq (Z (σ t)) (V (σ t)) :=
      le_trans (by positivity) (canonical_coercive (hz.stiefel _ hu) _)
    have hbound := pow_le_pow_left₀ (mul_nonneg hdp.le (hn _ hu)) hb 2
    rw [mul_pow, show w (σ t) ^ 2 = _ from Real.sq_sqrt he] at hbound
    rw [scale_speed]
    exact hbound

/-- The same distance is the infimum of lengths over all `C¹` joining
curves. The displayed geodesic realizes this infimum. -/
theorem distance_eq_infimum :
    geodesicDistance (frame m r (1, 0)) (frame m r (endpoint ε s)) =
      sInf {l : ℝ | ∃ Z V, JoiningCurve (frame m r (1, 0)) (frame m r (endpoint ε s)) Z V ∧
        canonicalLength Z V = l} := by
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨_, _, h.asGeodesic.asCurve, h.asGeodesic.length_eq.trans
    (h.distance_eq (h.minimizes hs)).symm⟩, ?_⟩
  rintro _ ⟨Z, V, hz, rfl⟩
  exact h.length_le hs hz

end MatrixCertificate
end Stiefel.Active
