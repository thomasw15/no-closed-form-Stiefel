import Stiefel.GeoMatrix
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel

/-!
# Parallel transport for the canonical metric

We use the full Christoffel function of Edelman, Arias and Smith,
*The geometry of algorithms with orthogonality constraints*, equations
(2.49)–(2.50) of the arXiv version. It reduces to the simpler equation
in the witness calculation. Uniqueness on the closed time interval follows
from the uniform bound on the norm of a continuous family of linear maps.
-/

noncomputable section
namespace Stiefel.Active

open Matrix Set
open scoped Matrix.Norms.Elementwise NNReal

variable {m r : ℕ}

/-- The negative canonical Christoffel function on a pair of velocities.
The equation for transport is `W' = canonicalParallelRhs X X' W`. -/
def canonicalParallelRhs (X D W : Mat m r) : Mat m r :=
  (-1 / 2 : ℝ) • (D * (Wᵀ * X) + W * (Dᵀ * X) +
    X * (Wᵀ * ((1 - X * Xᵀ) * D) + Dᵀ * ((1 - X * Xᵀ) * W)))

/-- The canonical acceleration is the diagonal of the parallel equation. -/
lemma canonicalParallelRhs_self (X D : Mat m r) (hd : Dᵀ * X = -(Xᵀ * D)) :
    canonicalParallelRhs X D D = matrixAcceleration X D := by
  have h0 : Dᵀ * ((1 - X * Xᵀ) * D) = Dᵀ * D + (Xᵀ * D) * (Xᵀ * D) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc X,
      ← Matrix.mul_assoc Dᵀ, hd, Matrix.neg_mul, sub_neg_eq_add]
  rw [canonicalParallelRhs, h0, hd, Matrix.mul_neg, Matrix.mul_add, matrixAcceleration]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma rhs_reduced (X D W : Mat m r) (hd : Dᵀ * X = -(Xᵀ * D))
    (hw : Xᵀ * W = 0) (hs : Wᵀ * D = Dᵀ * W) :
    canonicalParallelRhs X D W = matrixParallelRhs X D W := by
  have hw' : Wᵀ * X = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hw
  have h1 : (1 - X * Xᵀ) * W = W := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hw, Matrix.mul_zero, sub_zero]
  have h2 : Wᵀ * ((1 - X * Xᵀ) * D) = Wᵀ * D := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc X,
      ← Matrix.mul_assoc Wᵀ, hw', Matrix.zero_mul, sub_zero]
  rw [canonicalParallelRhs, h1, h2, hw', hd, Matrix.mul_zero, zero_add, Matrix.mul_neg,
    ← hs, Matrix.mul_add, matrixParallelRhs]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private def transportMap (X D : Mat m r) : Mat m r →L[ℝ] Mat m r :=
  LinearMap.toContinuousLinearMap
    { toFun := canonicalParallelRhs X D
      map_add' := by
        intro a b
        simp only [canonicalParallelRhs, transpose_add, Matrix.add_mul, Matrix.mul_add, smul_add]
        abel
      map_smul' := by
        intro c a
        simp only [canonicalParallelRhs, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          RingHom.id_apply, ← smul_add]
        rw [smul_comm] }

private lemma continuous_transport {X D : ℝ → Mat m r} (hx : Continuous X) (hd : Continuous D) :
    Continuous (fun t ↦ transportMap (X t) (D t)) := by
  apply continuous_clm_apply.mpr
  intro W
  change Continuous (fun t ↦ canonicalParallelRhs (X t) (D t) W)
  have hw : Continuous (fun _ : ℝ ↦ W) := continuous_const
  have hp : Continuous (fun t ↦ 1 - X t * (X t)ᵀ) :=
    continuous_const.sub (hx.matrix_mul hx.matrix_transpose)
  exact (continuous_const (y := (-1 / 2 : ℝ))).smul
    (((hd.matrix_mul (hw.matrix_transpose.matrix_mul hx)).add
      (hw.matrix_mul (hd.matrix_transpose.matrix_mul hx))).add
      (hx.matrix_mul ((hw.matrix_transpose.matrix_mul (hp.matrix_mul hd)).add
        (hd.matrix_transpose.matrix_mul (hp.matrix_mul hw)))))

private theorem linear_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E →L[ℝ] E} {V W : ℝ → E} (hc : Continuous T)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (T t (V t)) (Icc 0 1) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (T t (W t)) (Icc 0 1) t)
    (h0 : V 0 = W 0) : EqOn V W (Icc 0 1) := by
  have hnn : Continuous (fun t ↦ ‖T t‖₊) := by
    exact Continuous.nnnorm (f := T) hc
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)) hnn.continuousOn
  have ht : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith ‖T z‖₊ (T t) univ :=
    fun t h ↦ ((T t).lipschitz.weaken (hz (Ico_subset_Icc_self h))).lipschitzOnWith
  apply ODE_solution_unique_of_mem_Icc_right (v := fun t ↦ T t) (s := fun _ ↦ univ)
    ht (fun t h ↦ (hv t h).continuousWithinAt) _ (fun _ _ ↦ mem_univ _)
      (fun t h ↦ (hw t h).continuousWithinAt) _ (fun _ _ ↦ mem_univ _) h0
  · intro t h
    exact (hv t (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE h.2) (Icc_subset_Icc_left h.1))
  · intro t h
    exact (hw t (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE h.2) (Icc_subset_Icc_left h.1))

/-- Uniqueness holds for the full equation with no horizontality or
symmetry assumptions on either solution. -/
theorem transport_unique {X D V W : ℝ → Mat m r} (hx : Continuous X) (hd : Continuous D)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V (canonicalParallelRhs (X t) (D t) (V t)) (Icc 0 1) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt W (canonicalParallelRhs (X t) (D t) (W t)) (Icc 0 1) t)
    (h0 : V 0 = W 0) : EqOn V W (Icc 0 1) := by
  exact linear_unique (continuous_transport hx hd) hv hw h0

private lemma tangent_of_orthonormal {X : ℝ → Mat m r} {D : Mat m r} {t : ℝ}
    (h : ∀ s, (X s)ᵀ * X s = 1) (hd : HasDerivAt X D t) : Dᵀ * X t = -((X t)ᵀ * D) := by
  have hentry (i : Rows m r) (j : Cols m) :
      HasDerivAt (fun s ↦ X s i j) (D i j) t :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  apply eq_neg_of_add_eq_zero_left
  ext j k
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ (hentry i j).fun_mul (hentry i k))
  have ez : HasDerivAt (fun s ↦ ∑ i, X s i j * X s i k) 0 t := by
    apply (hasDerivAt_const t ((1 : Matrix (Cols m) (Cols m) ℝ) j k)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s ↦ congrArg (fun A ↦ A j k) (h s)
  simpa only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Matrix.zero_apply,
    Finset.sum_add_distrib] using he.unique ez

namespace MatrixCertificate

variable {u v g q ε s : ℝ} (h : MatrixCertificate m r u v g q ε s)
include h

theorem velocity_tangent (t : ℝ) :
    (speedVector m r u v g q t)ᵀ * path m r u v g q t =
      -((path m r u v g q t)ᵀ * speedVector m r u v g q t) :=
  tangent_of_orthonormal h.stiefel (h.derivative t)

theorem parallel_full (t : ℝ) : HasDerivAt (field m r u v g q)
    (canonicalParallelRhs (path m r u v g q t) (speedVector m r u v g q t)
      (field m r u v g q t)) t := by
  rw [rhs_reduced _ _ _ (h.velocity_tangent t) (h.horizontal t) (h.symmetric t)]
  exact h.parallel t

theorem parallel_unique {W : ℝ → Mat m r} (h0 : W 0 = reflected m r (0, 1))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W
      (canonicalParallelRhs (path m r u v g q t) (speedVector m r u v g q t) (W t))
        (Icc 0 1) t) : EqOn W (field m r u v g q) (Icc 0 1) :=
  transport_unique (continuous_iff_continuousAt.mpr fun t ↦ (h.derivative t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t ↦ (h.geodesic t).continuousAt) hw
    (fun t _ ↦ (h.parallel_full t).hasDerivWithinAt) (h0.trans h.field_initial.symm)

end MatrixCertificate
end Stiefel.Active
