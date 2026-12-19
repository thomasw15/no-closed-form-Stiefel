import Stiefel.GeoMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Frobenius products for the comparison of curve energies -/

noncomputable section

namespace Stiefel.Active

open Matrix
open scoped Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def pair (X Y : Matrix ι κ ℝ) : ℝ := trace (Xᵀ * Y)

lemma pair_sum (X Y : Matrix ι κ ℝ) :
    pair X Y = ∑ i, ∑ j, X i j * Y i j := by
  simp only [pair, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma pair_self (X : Matrix ι κ ℝ) : pair X X = ‖X‖ ^ 2 := by
  rw [pair_sum, frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← sq]
  · positivity

lemma pair_comm (X Y : Matrix ι κ ℝ) : pair X Y = pair Y X := by
  rw [pair, pair, ← trace_transpose, transpose_mul, transpose_transpose]

lemma pair_le (X Y : Matrix ι κ ℝ) : pair X Y ≤ ‖X‖ * ‖Y‖ := by
  apply le_trans (le_abs_self _)
  rw [← abs_of_nonneg (mul_nonneg (norm_nonneg X) (norm_nonneg Y)), ← sq_le_sq, mul_pow,
    ← pair_self, ← pair_self, pair_sum, pair_sum, pair_sum]
  simpa only [Fintype.sum_prod_type, sq] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
      (fun p => X p.1 p.2) (fun p => Y p.1 p.2))

lemma pair_sub_left (X Y Z : Matrix ι κ ℝ) : pair (X - Y) Z = pair X Z - pair Y Z := by
  simp only [pair, transpose_sub, Matrix.sub_mul, trace_sub]

lemma pair_sub_right (X Y Z : Matrix ι κ ℝ) : pair X (Y - Z) = pair X Y - pair X Z := by
  simp only [pair, Matrix.mul_sub, trace_sub]

lemma pair_add_left (X Y Z : Matrix ι κ ℝ) : pair (X + Y) Z = pair X Z + pair Y Z := by
  simp only [pair, transpose_add, Matrix.add_mul, trace_add]

lemma pair_add_right (X Y Z : Matrix ι κ ℝ) : pair X (Y + Z) = pair X Y + pair X Z := by
  simp only [pair, Matrix.mul_add, trace_add]

lemma pair_zero (X : Matrix ι κ ℝ) : pair X 0 = 0 := by simp [pair]

lemma pair_mul (X : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) (D : Matrix ι κ ℝ) :
    pair (X * A) D = pair A (Xᵀ * D) := by
  rw [pair, pair, transpose_mul, Matrix.mul_assoc]

lemma norm_project [DecidableEq κ] (X D : Matrix ι κ ℝ) (hX : Xᵀ * X = 1) :
    ‖Xᵀ * D‖ ≤ ‖D‖ := by
  have h := sq_nonneg ‖D - X * (Xᵀ * D)‖
  rw [← pair_self, pair_sub_left, pair_sub_right, pair_sub_right,
    pair_comm D (X * _), pair_mul, pair_mul, ← Matrix.mul_assoc Xᵀ X, hX, Matrix.one_mul,
    pair_self, pair_self] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

lemma deriv_pair {X Y : ℝ → Matrix ι κ ℝ} {D W : Matrix ι κ ℝ} {t : ℝ}
    (hX : HasDerivAt X D t) (hY : HasDerivAt Y W t) :
    HasDerivAt (fun s => pair (X s) (Y s)) (pair D (Y t) + pair (X t) W) t := by
  simp only [pair_sum, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt t hX).fun_mul (L.hasFDerivAt.comp_hasDerivAt t hY)

lemma deriv_mul_right {X : ℝ → Matrix ι κ ℝ} {D : Matrix ι κ ℝ} {t : ℝ}
    (hX : HasDerivAt X D t) (A : Matrix κ κ ℝ) :
    HasDerivAt (fun s => X s * A) (D * A) t := by
  let L : Matrix ι κ ℝ →ₗ[ℝ] Matrix ι κ ℝ :=
    { toFun := fun B => B * A
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX

end Stiefel.Active
