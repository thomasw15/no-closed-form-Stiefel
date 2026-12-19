import Stiefel.GeoNorm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The canonical exponential formula

The geodesic equation implies constancy of the ambient skew generator.
Multiplication by the inverse matrix exponential then makes the curve
constant. This identifies the path in the comparison proof with the
closed form for an *initial-value* geodesic in the introduction of geo40.
-/

noncomputable section

namespace Stiefel.Active

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

lemma deriv_matrix_product {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
    {X : ℝ → Matrix ι κ ℝ} {D : Matrix ι κ ℝ} {Y : ℝ → Matrix κ ρ ℝ}
    {W : Matrix κ ρ ℝ} {t : ℝ} (hX : HasDerivAt X D t) (hY : HasDerivAt Y W t) :
    HasDerivAt (fun s => X s * Y s) (D * Y t + X t * W) t := by
  have entry {ι κ : Type} [Fintype ι] [Fintype κ] {Z : ℝ → Matrix ι κ ℝ} {V : Matrix ι κ ℝ}
      (h : HasDerivAt Z V t) (i : ι) (j : κ) :
      HasDerivAt (fun s => Z s i j) (V i j) t :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s i j => (X s * Y s) i j)
    (fun i j => (D * Y t + X t * W) i j) t
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (entry hX i k).fun_mul (entry hY k j)

lemma deriv_matrix_transpose {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : ℝ → Matrix ι κ ℝ} {D : Matrix ι κ ℝ} {t : ℝ} (hX : HasDerivAt X D t) :
    HasDerivAt (fun s => (X s)ᵀ) Dᵀ t :=
  (Matrix.transposeLinearEquiv ι κ ℝ ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hX

variable {m r : ℕ}

/-- The skew generator in the initial-value geodesic formula. -/
def generator (X H : Mat m r) : Matrix (Rows m r) (Rows m r) ℝ :=
  H * Xᵀ - X * Hᵀ - X * (Xᵀ * H) * Xᵀ

def initialGeodesic (X H : Mat m r) (t : ℝ) : Mat m r :=
  exp (t • generator X H) * X

private lemma gen_action {X D : Mat m r} (hX : Xᵀ * X = 1) (ha : (Xᵀ * D)ᵀ = -(Xᵀ * D)) :
    generator X D * X = D := by
  rw [transpose_mul, transpose_transpose] at ha
  rw [generator, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, hX, Matrix.mul_one,
    Matrix.mul_assoc X, ha, Matrix.mul_neg, Matrix.mul_assoc (X * _), hX, Matrix.mul_one]
  abel

private lemma gen_deriv {X D : ℝ → Mat m r} {t : ℝ}
    (hd : HasDerivAt X (D t) t) (hdd : HasDerivAt D (matrixAcceleration (X t) (D t)) t)
    {A : Matrix (Cols m) (Cols m) ℝ} (ha : Aᵀ = -A) (hc : ∀ s, (X s)ᵀ * D s = A) :
    HasDerivAt (fun s => generator (X s) (D s)) 0 t := by
  simp only [generator, hc]
  apply (((deriv_matrix_product hdd (deriv_matrix_transpose hd)).sub
    (deriv_matrix_product hd (deriv_matrix_transpose hdd))).sub
    (deriv_matrix_product (deriv_mul_right hd A) (deriv_matrix_transpose hd))).congr_deriv
  have hm : ((D t)ᵀ * D t + A * A)ᵀ = (D t)ᵀ * D t + A * A := by
    rw [transpose_add, transpose_mul, transpose_transpose, transpose_mul, ha, neg_mul_neg]
  rw [matrixAcceleration, hc, transpose_sub, transpose_mul, transpose_mul, hm, ha]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

private lemma solve {X : ℝ → Mat m r} (B : Matrix (Rows m r) (Rows m r) ℝ)
    (h : ∀ t, HasDerivAt X (B * X t) t) (t : ℝ) :
    X t = exp (t • B) * X 0 := by
  let f (s : ℝ) := exp (s • -B) * X s
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    apply (deriv_matrix_product (hasDerivAt_exp_smul_const (-B) s) (h s)).congr_deriv
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have he := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  have he' : exp (-(t • B)) * X t = X 0 := by
    simpa only [f, smul_neg, zero_smul, neg_zero, exp_zero, Matrix.one_mul] using he
  rw [← he', ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • B)).neg_right,
    add_neg_cancel, exp_zero, Matrix.one_mul]

/-- The two-point witness satisfies exactly the initial-value exponential
formula with its certified initial velocity. -/
theorem MatrixCertificate.exponential {u v g q ε s : ℝ} (h : MatrixCertificate m r u v g q ε s)
    (t : ℝ) : path m r u v g q t =
      initialGeodesic (frame m r (1, 0)) (speedVector m r u v g q 0) t := by
  obtain ⟨A, ha, hc⟩ := h.vertical
  have hg (t : ℝ) := gen_deriv (h.derivative t) (h.geodesic t) ha hc
  have he (t : ℝ) := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  rw [initialGeodesic, ← h.initial]
  apply solve
  intro s
  apply (h.derivative s).congr_deriv
  rw [← he s, gen_action (h.stiefel s) (by rw [hc s, ha])]

theorem MatrixCertificate.tangent_velocity {u v g q ε s : ℝ}
    (h : MatrixCertificate m r u v g q ε s) (t : ℝ) :
    (path m r u v g q t)ᵀ * speedVector m r u v g q t +
      (speedVector m r u v g q t)ᵀ * path m r u v g q t = 0 := by
  obtain ⟨A, ha, hc⟩ := h.vertical
  have ht := congrArg Matrix.transpose (hc t)
  rw [transpose_mul, transpose_transpose, ha] at ht
  rw [hc, ht, add_neg_cancel]

end Stiefel.Active
