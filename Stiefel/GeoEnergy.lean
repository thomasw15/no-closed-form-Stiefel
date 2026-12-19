import Stiefel.GeoNorm

/-!
# A pointwise comparison of canonical energies

Compare a geodesic `X` of velocity `D` with a curve `Z = X + H` of velocity
`D + W`. The first variation is the derivative of the Frobenius product
of the momentum `2D − X(XᵀD)` with `H`. The orthonormality constraints
make the remaining terms at least quadratic in the deviations `H,W`.

For small speeds we absorb the mixed terms by adding
`(1 − t) ‖H‖² / 16` to that product. The resulting estimate avoids a
normal-neighborhood or injectivity-radius assumption.
-/

noncomputable section

namespace Stiefel.Active

open Matrix
open scoped Matrix.Norms.Frobenius

variable {m r : ℕ}

abbrev Square (m : ℕ) := Matrix (Cols m) (Cols m) ℝ

def momentum (X D : Mat m r) (A : Square m) : Mat m r := D + D - X * A

def momentumRate (X D : Mat m r) (A : Square m) : Mat m r :=
  matrixAcceleration X D + matrixAcceleration X D - D * A

private lemma adjoint (A : Square m) (H D : Mat m r) :
    pair A (Hᵀ * D) = pair (D * Aᵀ) H := by
  rw [← pair_mul, pair_comm, pair, pair, transpose_mul, transpose_transpose,
    Matrix.mul_assoc A, trace_mul_comm A, Matrix.mul_assoc]

private lemma constraint {X Z : Mat m r} (hX : Xᵀ * X = 1) (hZ : Zᵀ * Z = 1)
    (H : Mat m r) (hz : Z = X + H) (M : Square m) (hm : Mᵀ = M) :
    pair (X * M) H + pair (X * M) H = -pair M (Hᵀ * H) := by
  have h : Xᵀ * H + Hᵀ * X + Hᵀ * H = 0 := by
    rw [hz, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hX,
      add_assoc, ← add_assoc (Xᵀ * H)] at hZ
    exact add_left_cancel (hZ.trans (add_zero _).symm)
  have e := congrArg (pair M) h
  rw [pair_add_right, pair_add_right, pair_zero, adjoint M H, hm, ← pair_mul] at e
  exact eq_neg_of_add_eq_zero_left e

private lemma rate_identity {X D Z : Mat m r} {A : Square m} (hX : Xᵀ * X = 1)
    (hZ : Zᵀ * Z = 1) (hA : Xᵀ * D = A) (ha : Aᵀ = -A)
    (H : Mat m r) (hz : Z = X + H) :
    pair (momentumRate X D A) H = pair (D * A) H + pair (Dᵀ * D + A * A) (Hᵀ * H) := by
  have hm : (Dᵀ * D + A * A)ᵀ = Dᵀ * D + A * A := by
    rw [transpose_add, transpose_mul, transpose_transpose, transpose_mul, ha, neg_mul_neg]
  have h := constraint hX hZ H hz _ hm
  simp only [momentumRate, matrixAcceleration, hA, pair_sub_left, pair_add_left]
  rw [pair_add_left] at h
  linarith

private lemma canonical_pair (X D : Mat m r) :
    canonicalSq X D = pair D D - (1 / 2 : ℝ) * pair (Xᵀ * D) (Xᵀ * D) := rfl

private lemma expansion {X D Z : Mat m r} {A : Square m} (hX : Xᵀ * X = 1)
    (hZ : Zᵀ * Z = 1) (hA : Xᵀ * D = A) (ha : Aᵀ = -A)
    (H W : Mat m r) (hz : Z = X + H) :
    canonicalSq Z (D + W) - canonicalSq X D -
       (pair (momentumRate X D A) H + pair (momentum X D A) W) =
      canonicalSq Z W - pair A (Hᵀ * W) - pair (Hᵀ * D) (Zᵀ * W) -
        1 / 2 * pair (Hᵀ * D) (Hᵀ * D) - pair (Dᵀ * D + A * A) (Hᵀ * H) := by
  have hd : Zᵀ * D = A + Hᵀ * D := by rw [hz, transpose_add, Matrix.add_mul, hA]
  have hw : pair A (Zᵀ * W) = pair (X * A) W + pair A (Hᵀ * W) := by
    rw [hz, transpose_add, Matrix.add_mul, pair_add_right, pair_mul]
  have had : pair A (Hᵀ * D) = -pair (D * A) H := by
    rw [adjoint, ha, Matrix.mul_neg]
    simp [pair]
  rw [rate_identity hX hZ hA ha H hz]
  simp only [canonical_pair, momentum, Matrix.mul_add, hd, hA, pair_add_left, pair_add_right,
    pair_sub_left]
  rw [pair_comm W D, pair_comm (Hᵀ * D) A, pair_comm (Zᵀ * W) A,
    pair_comm (Zᵀ * W) (Hᵀ * D), hw, had]
  ring

lemma canonical_coercive {X : Mat m r} (hX : Xᵀ * X = 1) (D : Mat m r) :
    1 / 2 * ‖D‖ ^ 2 ≤ canonicalSq X D := by
  rw [canonical_pair, pair_self, pair_self]
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_project X D hX)
  linarith

private lemma transpose_bound (X Y : Mat m r) : ‖Xᵀ * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  simpa using (frobenius_norm_mul Xᵀ Y)

private lemma err_bound {X D Z : Mat m r} {A : Square m} (hX : Xᵀ * X = 1)
    (hZ : Zᵀ * Z = 1) (hA : Xᵀ * D = A) (hs : ‖D‖ ≤ 1/32) (H W : Mat m r) :
    pair A (Hᵀ * W) + pair (Hᵀ * D) (Zᵀ * W) + 1 / 2 * pair (Hᵀ * D) (Hᵀ * D) +
      pair (Dᵀ * D + A * A) (Hᵀ * H) ≤
      1 / 16 * ‖H‖ * ‖W‖ + 5 / 2048 * ‖H‖ ^ 2 := by
  have ha : ‖A‖ ≤ 1/32 := hA ▸ (norm_project X D hX).trans hs
  have hd := (transpose_bound H D).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg H))
  have hm : ‖Dᵀ * D + A * A‖ ≤ 2 * (1 / 32) ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [two_mul, sq]
    exact add_le_add ((transpose_bound D D).trans (mul_self_le_mul_self (norm_nonneg D) hs))
      ((frobenius_norm_mul A A).trans (mul_self_le_mul_self (norm_nonneg A) ha))
  rw [pair_self]
  calc
    _ ≤ 1/32 * (‖H‖ * ‖W‖) + (‖H‖ * (1/32)) * ‖W‖ + 1/2 * (‖H‖ * (1/32)) ^ 2 +
        (2 * (1/32)^2) * (‖H‖ * ‖H‖) := by
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · exact (pair_le _ _).trans (mul_le_mul ha (transpose_bound H W) (norm_nonneg _) (by norm_num))
      · exact (pair_le _ _).trans (mul_le_mul hd (norm_project Z W hZ) (norm_nonneg _) (by positivity))
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by norm_num)
      · exact (pair_le _ _).trans (mul_le_mul hm (transpose_bound H H) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The boundary term used in the energy comparison. -/
def comparison (X D H : Mat m r) (A : Square m) (t : ℝ) : ℝ :=
  pair (momentum X D A) H + (1 - t) / 16 * pair H H

def comparisonRate (X D H W : Mat m r) (A : Square m) (t : ℝ) : ℝ :=
  pair (momentumRate X D A) H + pair (momentum X D A) W -
    1 / 16 * pair H H + (1 - t) / 8 * pair H W

theorem comparison_deriv {X D H : ℝ → Mat m r} {W : Mat m r} (A : Square m) {t : ℝ}
    (hX : HasDerivAt X (D t) t) (hD : HasDerivAt D (matrixAcceleration (X t) (D t)) t)
    (hH : HasDerivAt H W t) :
    HasDerivAt (fun s => comparison (X s) (D s) (H s) A s)
      (comparisonRate (X t) (D t) (H t) W A t) t := by
  have hp : HasDerivAt (fun s => momentum (X s) (D s) A) (momentumRate (X t) (D t) A) t :=
    (hD.add hD).sub (deriv_mul_right hX A)
  have ht := ((hasDerivAt_id' t).const_sub 1).div_const 16
  apply ((deriv_pair hp hH).add (ht.mul (deriv_pair hH hH))).congr_deriv
  rw [comparisonRate, pair_comm W (H t)]
  ring

theorem comparison_le {X D Z V : Mat m r} {A : Square m} (hX : Xᵀ * X = 1)
    (hZ : Zᵀ * Z = 1) (hA : Xᵀ * D = A) (ha : Aᵀ = -A)
    (hs : canonicalSq X D < 1/2048) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    comparisonRate X D (Z - X) (V - D) A t + ‖Z - X‖ ^ 2 / 32 ≤
      canonicalSq Z V - canonicalSq X D := by
  let H := Z - X
  let W := V - D
  have hd : ‖D‖ ≤ 1/32 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/32)).mp
    linarith [canonical_coercive hX D]
  have he := expansion hX hZ hA ha H W (by simp [H])
  rw [show D + W = V by dsimp [W]; abel] at he
  have hmix : (1 - t) / 8 * pair H W ≤ 1 / 8 * ‖H‖ * ‖W‖ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pair_le H W) (by linarith [ht.2])).trans
      (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity))
  change comparisonRate X D H W A t + ‖H‖ ^ 2 / 32 ≤ _
  rw [comparisonRate, pair_self]
  linarith only [he, hmix, canonical_coercive hZ W, err_bound hX hZ hA hd H W,
    sq_nonneg (‖W‖ - 3/16 * ‖H‖), sq_nonneg ‖H‖]

end Stiefel.Active
