import Stiefel.GeoExponential
import Stiefel.GeoEnergy
import Stiefel.Uniqueness

/-!
# Canonical metric and connection in real matrix coordinates

We check the defining properties directly. The correction in the
covariant derivative is symmetric in the two tangent arguments.
The resulting derivative is tangent and obeys the product rule for the
canonical metric. All claims concern real matrices and ordinary derivatives.
-/

noncomputable section

namespace Stiefel.Active

open Matrix
open scoped Matrix.Norms.Frobenius

variable {m r : ℕ}

def IsTangent (X D : Mat m r) : Prop := Xᵀ * D + Dᵀ * X = 0

def canonicalMetric (X W U : Mat m r) : ℝ :=
  pair W U - 1/2 * pair (Xᵀ * W) (Xᵀ * U)

/-- The connection evaluated along a curve, given the ordinary derivative
`W'` of a field `W` and the velocity `D` of its base point `X`. -/
def covariantVelocity (X D W W' : Mat m r) : Mat m r :=
  W' - canonicalParallelRhs X D W

theorem canonicalMetric_self (X W : Mat m r) : canonicalMetric X W W = canonicalSq X W := rfl

theorem canonicalMetric_symm (X W U : Mat m r) :
    canonicalMetric X W U = canonicalMetric X U W := by
  rw [canonicalMetric, canonicalMetric, pair_comm W, pair_comm (Xᵀ * W)]

theorem canonicalMetric_positive {X W : Mat m r} (hX : Xᵀ * X = 1) (hW : W ≠ 0) :
    0 < canonicalMetric X W W := by
  have hn := norm_pos_iff.mpr hW
  exact lt_of_lt_of_le (by positivity) (canonical_coercive hX W)

/-- Trace form of the canonical metric displayed in the paper. -/
theorem canonicalMetric_trace (X W U : Mat m r) :
    canonicalMetric X W U =
      trace (Wᵀ * ((1 - (1 / 2 : ℝ) • (X * Xᵀ)) * U)) := by
  rw [canonicalMetric, pair, pair, transpose_mul, transpose_transpose, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, Matrix.mul_assoc Wᵀ X, Matrix.mul_assoc X Xᵀ]

theorem canonicalMetric_linear (X W U V : Mat m r) (a : ℝ) :
    canonicalMetric X W (a • U + V) =
      a * canonicalMetric X W U + canonicalMetric X W V := by
  simp only [canonicalMetric_trace, Matrix.mul_add, Matrix.mul_smul, trace_add,
    trace_smul, smul_eq_mul]

theorem canonical_correction_linear (X D W U : Mat m r) (a : ℝ) :
    canonicalParallelRhs X D (a • W + U) =
      a • canonicalParallelRhs X D W + canonicalParallelRhs X D U := by
  simp only [canonicalParallelRhs, transpose_add, transpose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  simp only [smul_comm (-1 / 2 : ℝ) a]
  abel

/-- Symmetry of the Christoffel term is the torsion-free condition. -/
theorem canonical_torsion_free (X D W : Mat m r) :
    canonicalParallelRhs X D W = canonicalParallelRhs X W D := by
  rw [canonicalParallelRhs, canonicalParallelRhs, add_comm (D * _),
    add_comm (Wᵀ * _)]

private lemma skew {X D : Mat m r} (h : IsTangent X D) :
    (Xᵀ * D)ᵀ = -(Xᵀ * D) := by
  rw [transpose_mul, transpose_transpose]
  exact eq_neg_of_add_eq_zero_right h

private lemma skew_pair {S A : Square m} (hs : Sᵀ = S) (ha : Aᵀ = -A) :
    pair S A = 0 := by
  have h : trace (S * A) = -trace (S * A) := by
    calc
      _ = trace (S * A)ᵀ := (trace_transpose _).symm
      _ = _ := by rw [transpose_mul, ha, hs, Matrix.neg_mul, trace_neg, trace_mul_comm]
  rw [pair, hs]
  linarith

private def normalTerm (X D W : Mat m r) : Square m :=
  Wᵀ * D + Dᵀ * W + ((Xᵀ * W) * (Xᵀ * D) + (Xᵀ * D) * (Xᵀ * W))

private lemma normal_symm {X D W : Mat m r} (hd : IsTangent X D) (hw : IsTangent X W) :
    (normalTerm X D W)ᵀ = normalTerm X D W := by
  rw [normalTerm, transpose_add, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, transpose_add, transpose_mul (Xᵀ * W),
    transpose_mul (Xᵀ * D), skew hd, skew hw, neg_mul_neg, neg_mul_neg, add_comm (Dᵀ * W), add_comm ((Xᵀ * D) * _)]

private lemma horizontal_part {X D W : Mat m r} (hw : IsTangent X W) :
    Wᵀ * ((1 - X * Xᵀ) * D) = Wᵀ * D + (Xᵀ * W) * (Xᵀ * D) := by
  have h : Wᵀ * X = -(Xᵀ * W) := eq_neg_of_add_eq_zero_right hw
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc X,
    ← Matrix.mul_assoc Wᵀ, h, Matrix.neg_mul, sub_neg_eq_add]

private lemma correction {X D W : Mat m r} (hd : IsTangent X D) (hw : IsTangent X W) :
    canonicalParallelRhs X D W + canonicalParallelRhs X D W =
      D * (Xᵀ * W) + W * (Xᵀ * D) - X * normalTerm X D W := by
  have h1 : Wᵀ * X = -(Xᵀ * W) := eq_neg_of_add_eq_zero_right hw
  have h2 : Dᵀ * X = -(Xᵀ * D) := eq_neg_of_add_eq_zero_right hd
  rw [canonicalParallelRhs, horizontal_part hw, horizontal_part hd, h1, h2, Matrix.mul_neg,
    Matrix.mul_neg, ← add_smul, show (-1/2:ℝ) + -1/2 = -1 by norm_num, neg_one_smul,
    normalTerm]
  simp only [Matrix.mul_add]
  abel

private lemma vertical_correction {X D W : Mat m r} (hx : Xᵀ * X = 1)
    (hd : IsTangent X D) (hw : IsTangent X W) :
    Xᵀ * canonicalParallelRhs X D W + Xᵀ * canonicalParallelRhs X D W =
      -(Wᵀ * D + Dᵀ * W) := by
  rw [← Matrix.mul_add, correction hd hw, Matrix.mul_sub, Matrix.mul_add,
    ← Matrix.mul_assoc Xᵀ D, ← Matrix.mul_assoc Xᵀ W, ← Matrix.mul_assoc Xᵀ X,
    hx, Matrix.one_mul, normalTerm]
  abel

private lemma vertical_symm {X D W : Mat m r} (hx : Xᵀ * X = 1)
    (hd : IsTangent X D) (hw : IsTangent X W) :
    (Xᵀ * canonicalParallelRhs X D W)ᵀ = Xᵀ * canonicalParallelRhs X D W := by
  have h := vertical_correction hx hd hw
  have h' := congrArg Matrix.transpose h
  rw [transpose_add, transpose_neg, transpose_add, transpose_mul Wᵀ, transpose_mul Dᵀ,
    transpose_transpose, transpose_transpose, add_comm (Dᵀ * W)] at h'
  ext i j
  have hh := congrArg (fun M : Square m => M i j) (h'.trans h.symm)
  simp only [Matrix.add_apply] at hh
  linarith

private lemma tangent_rate {X D W : Mat m r} (hx : Xᵀ * X = 1)
    (hd : IsTangent X D) (hw : IsTangent X W) :
    Xᵀ * canonicalParallelRhs X D W + (canonicalParallelRhs X D W)ᵀ * X =
      -(Wᵀ * D + Dᵀ * W) := by
  have h := vertical_symm hx hd hw
  rw [transpose_mul, transpose_transpose] at h
  rw [h, vertical_correction hx hd hw]

/-- The covariant derivative of a tangent field along a frame curve is tangent. -/
theorem covariant_tangent {X W : ℝ → Mat m r} {D W' : Mat m r} {t : ℝ}
    (hx : (X t)ᵀ * X t = 1) (hd : IsTangent (X t) D)
    (hw : ∀ s, IsTangent (X s) (W s))
    (dx : HasDerivAt X D t) (dw : HasDerivAt W W' t) :
    IsTangent (X t) (covariantVelocity (X t) D (W t) W') := by
  have he := (deriv_matrix_product (deriv_matrix_transpose dx) dw).add
    (deriv_matrix_product (deriv_matrix_transpose dw) dx)
  have hz := he.unique ((hasDerivAt_const t (0 : Square m)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hw))
  have hr := tangent_rate hx hd (hw t)
  rw [IsTangent, covariantVelocity, Matrix.mul_sub, transpose_sub, Matrix.sub_mul]
  calc
    _ = Dᵀ * W t + (X t)ᵀ * W' + (W'ᵀ * X t + (W t)ᵀ * D) := by
      rw [show ∀ a b c d : Square m, a - b + (c - d) = a + c - (b + d)
        from fun _ _ _ _ => by abel, hr]
      abel
    _ = 0 := hz

private lemma correction_pair {X D W U : Mat m r} (hd : IsTangent X D)
    (hw : IsTangent X W) (hu : IsTangent X U) :
    pair (canonicalParallelRhs X D W) U + pair (canonicalParallelRhs X D W) U =
      pair (Xᵀ * W) (Dᵀ * U) + pair (Xᵀ * D) (Wᵀ * U) := by
  rw [← pair_add_left, correction hd hw, pair_sub_left, pair_add_left,
    pair_mul, pair_mul, pair_mul, skew_pair (normal_symm hd hw) (skew hu), sub_zero]

private lemma mixed_pair {X D : Mat m r} (hd : IsTangent X D) (W U : Mat m r) :
    pair (Xᵀ * D) (Wᵀ * U) + pair (Xᵀ * D) (Uᵀ * W) = 0 := by
  rw [← pair_add_right, pair_comm]
  apply skew_pair _ (skew hd)
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]

/-- Metric compatibility along a frame curve, expressed as the exact product
rule for a pair of tangent fields. -/
theorem canonical_metric_compatible {X W U : ℝ → Mat m r} {D W' U' : Mat m r} {t : ℝ}
    (hx : (X t)ᵀ * X t = 1) (hd : IsTangent (X t) D)
    (hw : IsTangent (X t) (W t)) (hu : IsTangent (X t) (U t))
    (dx : HasDerivAt X D t) (dw : HasDerivAt W W' t) (du : HasDerivAt U U' t) :
    HasDerivAt (fun s => canonicalMetric (X s) (W s) (U s))
      (canonicalMetric (X t) (covariantVelocity (X t) D (W t) W') (U t) +
        canonicalMetric (X t) (W t) (covariantVelocity (X t) D (U t) U')) t := by
  have dxw := deriv_matrix_product (deriv_matrix_transpose dx) dw
  have dxu := deriv_matrix_product (deriv_matrix_transpose dx) du
  apply ((deriv_pair dw du).sub ((deriv_pair dxw dxu).const_mul (1/2))).congr_deriv
  simp only [canonicalMetric, covariantVelocity, Matrix.mul_sub, pair_add_left, pair_add_right,
    pair_sub_left, pair_sub_right]
  rw [skew_pair (vertical_symm hx hd hw) (skew hu),
    pair_comm ((X t)ᵀ * W t) ((X t)ᵀ * canonicalParallelRhs _ _ _),
    skew_pair (vertical_symm hx hd hu) (skew hw), pair_comm (W t) (canonicalParallelRhs _ _ _),
    pair_comm (Dᵀ * W t) ((X t)ᵀ * U t)]
  linarith only [correction_pair hd hw hu, correction_pair hd hu hw, mixed_pair hd (W t) (U t)]

/-- In particular the transport equation is precisely zero covariant velocity. -/
theorem covariant_zero_iff (X D W W' : Mat m r) :
    covariantVelocity X D W W' = 0 ↔ W' = canonicalParallelRhs X D W :=
  sub_eq_zero

end Stiefel.Active
