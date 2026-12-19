import Stiefel.Length
import Stiefel.GeoExponential
import Stiefel.Inputs
import Stiefel.Obstruction

/-!
# Theorem 3.1 of *No closed-form formula for Stiefel geodesics*

The statement uses the actual entries of a shortest geodesic, its initial
velocity, and a parallel field. The distance is an infimum over joining
geodesics. The radius is arbitrary, so the obstruction occurs as close to
the diagonal as desired. All four exclusions use the same input curve.
-/

noncomputable section

namespace Stiefel
open Active Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

variable {m r : ℕ}

/-- The fixed frame X in the proof of Theorem 3.1. -/
def baseFrame (m r : ℕ) : Mat m r := frame m r (1, 0)

/-- The fixed tangent vector H, with a reflected identity in the second block. -/
def initialVector (m r : ℕ) : Mat m r := reflected m r (0, 1)

/-- The elementary curve of endpoints Y(s). -/
def endFrame (m r : ℕ) (ε s : ℝ) : Mat m r := frame m r (endpoint ε s)

/-- A genuine analytic germ at zero, excluded even after allowing arbitrary
intermediate differential field extensions. The second exclusion uses exactly
the varying entries of the input frames and all complex constants. -/
def NoFormula (inputs : Set Mero) (f : ℝ → ℝ) : Prop :=
  ∃ hf : AnalyticAt ℝ f 0,
    ¬ Representable Mero.D parameterGerm (Mero.realGerm f hf) ∧
    ¬ InInputs inputs (Mero.realGerm f hf)

private theorem noFormula_of_eq {f g : ℝ → ℝ} {ε : ℝ} {hf : AnalyticAt ℝ f 0}
    (h : ¬ Representable Mero.D parameterGerm (Mero.realGerm f hf))
    (he : g =ᶠ[𝓝 (0 : ℝ)] f) : NoFormula (endpointInputs m r ε) g := by
  have hg := hf.congr he.symm
  refine ⟨hg, ?_⟩
  have e : Mero.realGerm g hg = Mero.realGerm f hf :=
    Mero.ofAnalytic_eq_iff.mpr (he.fun_comp Complex.ofReal)
  rw [e]
  exact ⟨h, fun hh => h (inInputs_representable hh)⟩

/-- Parallel transport along a given curve with the canonical connection. -/
structure IsParallel (Z V W : ℝ → Mat m r) (H : Mat m r) : Prop where
  initial : W 0 = H
  equation : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W
    (canonicalParallelRhs (Z t) (V t) (W t)) (Icc 0 1) t

/-- Existence and uniqueness on the interval for the two boundary problems. -/
structure Solves (X Y H : Mat m r) (γ V W : ℝ → Mat m r) : Prop where
  shortest : Geodesic X Y γ V (geodesicDistance X Y)
  length_bound : ∀ Z U, JoiningCurve X Y Z U → geodesicDistance X Y ≤ canonicalLength Z U
  exponential : ∀ t ∈ Icc (0 : ℝ) 1, γ t = initialGeodesic X (V 0) t
  velocity_tangent : ∀ t ∈ Icc (0 : ℝ) 1, (γ t)ᵀ * V t + (V t)ᵀ * γ t = 0
  unique : ∀ Z U, Geodesic X Y Z U (geodesicDistance X Y) →
    EqOn Z γ (Icc 0 1) ∧ EqOn U V (Icc 0 1)
  tangent : ∀ t ∈ Icc (0 : ℝ) 1, (γ t)ᵀ * W t + (W t)ᵀ * γ t = 0
  parallel : IsParallel γ V W H
  unique_parallel : ∀ Z U P, Geodesic X Y Z U (geodesicDistance X Y) →
    IsParallel Z U P H → EqOn P W (Icc 0 1)

private theorem solves_of_short {ε s u v g q : ℝ} (h : MatrixCertificate m r u v g q ε s)
    (hsmall : 2 * (v ^ 2 + (g * v) ^ 2) < 1 / 2048) :
    Solves (baseFrame m r) (endFrame m r ε s) (initialVector m r)
      (path m r u v g q) (speedVector m r u v g q) (field m r u v g q) := by
  have μ := h.minimizes hsmall
  refine ⟨?_, fun _ _ hz => h.length_le hsmall hz, fun t _ => h.exponential t,
    fun t _ => h.tangent_velocity t, fun _ _ hz => h.minimizer_eq μ hz, ?_,
    ⟨h.field_initial, fun t _ => (h.parallel_full t).hasDerivWithinAt⟩,
    fun _ _ _ hz hw => h.minimizing_transport μ hz hw.initial hw.equation⟩
  · unfold baseFrame endFrame
    rw [h.distance_eq μ]
    exact h.asGeodesic
  · intro t _
    have he := congrArg transpose (h.horizontal t)
    simp only [transpose_mul, transpose_transpose, transpose_zero] at he
    rw [h.horizontal, he, add_zero]

/-- The joint witness of (3.1). Index blocks have sizes (2,2,m,r) and (2,m).
The logarithm is the initial velocity of the unique minimizing geodesic. -/
structure Witness (m r : ℕ) (ε ρ : ℝ) (γ V W : ℝ → ℝ → Mat m r) : Prop where
  point : (baseFrame m r)ᵀ * baseFrame m r = 1
  tangent : (baseFrame m r)ᵀ * initialVector m r + (initialVector m r)ᵀ * baseFrame m r = 0
  endpoints : ∀ s, (endFrame m r ε s)ᵀ * endFrame m r ε s = 1
  elementary : ∀ i j, ∃ a b c : ℝ, ∀ s, endFrame m r ε s i j =
    a + b * Real.cos s + c * Real.sin s
  analytic : ∀ i j t, AnalyticAt ℝ (fun s => endFrame m r ε s i j) t
  near : ∀ᶠ s in 𝓝 (0 : ℝ),
    geodesicDistance (baseFrame m r) (endFrame m r ε s) < ρ ∧
    Solves (baseFrame m r) (endFrame m r ε s) (initialVector m r) (γ s) (V s) (W s)
  logarithm : NoFormula (endpointInputs m r ε) (fun s => V s 0 row2 col1)
  midpoint : NoFormula (endpointInputs m r ε) (fun s => γ s (1 / 2) row3 col1)
  distance : NoFormula (endpointInputs m r ε)
    (fun s => geodesicDistance (baseFrame m r) (endFrame m r ε s))
  transport : NoFormula (endpointInputs m r ε) (fun s => W s 1 row3 col1)

private theorem all_endpoints (m r : ℕ) (ε s : ℝ) :
    (endFrame m r ε s)ᵀ * endFrame m r ε s = 1 := by
  apply frame_orthonormal
  have h : (Real.sin ε : ℂ) ^ 2 + (Real.cos ε : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq ε
  simp only [endpoint, gram, map_mul, map_neg, Complex.conj_ofReal, conj_rot]
  have he := rot_unit (-s)
  linear_combination ((Real.sin ε : ℂ) ^ 2 + (Real.cos ε : ℂ) ^ 2) * he + h

namespace Branch
variable {ε : ℝ} (b : Branch ε)

/-- The three time-dependent real matrix fields, as functions of the endpoint parameter. -/
def curve (m r : ℕ) (s : ℝ) := path m r (b.u s) (b.v s) (b.g s) (b.q s)
def velocity (m r : ℕ) (s : ℝ) := speedVector m r (b.u s) (b.v s) (b.g s) (b.q s)
def transported (m r : ℕ) (s : ℝ) := field m r (b.u s) (b.v s) (b.g s) (b.q s)

theorem certificates (m r : ℕ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), MatrixCertificate m r (b.u s) (b.v s) (b.g s) (b.q s) ε s :=
  b.near.mono fun _ h => (certificate h.phase h.unit h.cosv h.gsin h.qsin).matrices m r

theorem small_energy {ρ : ℝ} (hε : 0 < ε) (hs : ε < 1 / 64) (hr : 2 * ε < ρ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), b.energy s < 1/2048 ∧ Real.sqrt (b.energy s) < ρ := by
  have he : b.energy 0 = 2 * ε ^ 2 := by simp [energy, b.v_zero, b.g_zero]
  have hl : b.energy 0 < 1 / 2048 := by rw [he]; nlinarith
  have hd : Real.sqrt (b.energy 0) < ρ := by
    rw [he, Real.sqrt_lt' (by linarith : 0 < ρ)]
    nlinarith
  exact (b.energy_analytic.continuousAt.eventually (gt_mem_nhds hl)).and
    ((b.length_analytic hε).continuousAt.eventually (gt_mem_nhds hd))

theorem witness (m r : ℕ) {ρ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (hs : ε < 1 / 64) (hr : 2 * ε < ρ) :
    Witness m r ε ρ (b.curve m r) (b.velocity m r) (b.transported m r) := by
  obtain ⟨hv, hm, hd, ht⟩ := b.four_exclusions hε hπ
  have hc := b.certificates m r
  have hsmall := b.small_energy hε hs hr
  refine ⟨frame_orthonormal _ _ _ (by simp [gram]), ?_, all_endpoints m r ε,
    endpoint_elementary ε, endpoint_analytic ε, ?_, ?_, ?_, ?_, ?_⟩
  · have hz := reflected_horizontal m r (1, 0) (0, 1) (by simp [gram])
    have hz' := congrArg transpose hz
    simp only [transpose_mul, transpose_transpose, transpose_zero] at hz'
    unfold baseFrame initialVector
    rw [hz, hz', add_zero]
  · filter_upwards [hc, hsmall] with s h hL
    refine ⟨?_, solves_of_short h hL.1⟩
    unfold baseFrame endFrame
    rw [h.distance_eq (h.minimizes hL.1)]
    exact hL.2
  · exact noFormula_of_eq hv (hc.mono fun _ h => h.log_entry)
  · exact noFormula_of_eq hm (hc.mono fun _ h => h.mid_entry)
  · apply noFormula_of_eq hd
    filter_upwards [hc, hsmall] with s h hL
    exact h.distance_eq (h.minimizes hL.1)
  · exact noFormula_of_eq ht (hc.mono fun _ h => h.transport_entry)

end Branch

/-- The construction works with any number of stationary columns and unused rows. -/
theorem exists_witness (m r : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 2 ∧
      ∃ γ V W : ℝ → ℝ → Mat m r, Witness m r ε ρ γ V W := by
  let c := min (Real.pi / 2) (min (1 / 64) (ρ / 2))
  have hpos : 0 < c := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨ε, hε, hlt⟩ := exists_between hpos
  obtain ⟨hπ, hsmall⟩ := lt_min_iff.mp hlt
  obtain ⟨hs, hρ'⟩ := lt_min_iff.mp hsmall
  obtain ⟨b⟩ := branch_exists hε hπ
  exact ⟨ε, hε, hπ, _, _, _, b.witness m r hε hπ hs (by linarith)⟩

/-- **Theorem 3.1.** In every admissible dimension and inside every positive
distance bound there is one elementary analytic endpoint family witnessing
all four impossibility claims. The frame and tangent vector are fixed. -/
theorem theorem_3_1 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 2)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let m := k - 2
    let r := n - k - 2
    Fintype.card (Cols m) = k ∧ Fintype.card (Rows m r) = n ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 2 ∧
      ∃ γ V W : ℝ → ℝ → Mat m r, Witness m r ε ρ γ V W := by
  intro m r
  obtain ⟨hc, hr⟩ := dimensions (n := n) hk (by omega)
  exact ⟨hc, hr, exists_witness m r ρ hρ⟩

end Stiefel
