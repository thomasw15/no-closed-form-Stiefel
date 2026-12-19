import Stiefel.Geometry
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-!
# From complex blocks to real Stiefel matrices

There are `m` stationary columns and `r` unused rows. Thus the frame has
`k = 2 + m` columns and `n = 4 + m + r` rows. Sum indices preserve the
order of the four row blocks in the paper, including empty blocks.
-/

noncomputable section

namespace Stiefel.Active

open Matrix
open scoped ComplexConjugate Matrix.Norms.Elementwise

abbrev Rows (m r : ℕ) := (Fin 2 ⊕ Fin 2) ⊕ (Fin m ⊕ Fin r)
abbrev Cols (m : ℕ) := Fin 2 ⊕ Fin m
abbrev Mat (m r : ℕ) := Matrix (Rows m r) (Cols m) ℝ

def row2 {m r : ℕ} : Rows m r := Sum.inl (Sum.inl 1)
def row3 {m r : ℕ} : Rows m r := Sum.inl (Sum.inr 0)
def col1 {m : ℕ} : Cols m := Sum.inl 0

private abbrev Two := Matrix (Fin 2) (Fin 2) ℝ
private abbrev Four := Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ

/-- Complex multiplication as a real-linear map on the plane. -/
def lin : ℂ →ₗ[ℝ] Two where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Complex multiplication after reflection in the real axis. -/
def anti : ℂ →ₗ[ℝ] Two where
  toFun z := !![z.re, z.im; z.im, -z.re]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma lin_transpose (z : ℂ) : (lin z)ᵀ = lin (conj z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lin]

private lemma anti_transpose (z : ℂ) : (anti z)ᵀ = anti z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma lin_one : lin 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lin]

private lemma lin_mul (z w : ℂ) : lin z * lin w = lin (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lin] <;> ring

private lemma lin_anti (z w : ℂ) : lin z * anti w = anti (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lin, anti] <;> ring

private lemma anti_lin (z w : ℂ) : anti z * lin w = anti (z * conj w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lin, anti]
  ring

private def stack (ρ : ℂ →ₗ[ℝ] Two) : Block →ₗ[ℝ] Four where
  toFun z := fromRows (ρ z.1) (ρ z.2)
  map_add' z w := by
    ext i j
    cases i <;> simp
  map_smul' c z := by
    ext i j
    cases i <;> simp [-Complex.real_smul]

private lemma stack_gram (z w : Block) :
    (stack lin z)ᵀ * stack lin w = lin (gram z w) := by
  simp only [stack, LinearMap.coe_mk, AddHom.coe_mk, transpose_fromRows, fromCols_mul_fromRows,
    lin_transpose, lin_mul, gram, map_add]

private lemma stack_cross (z w : Block) :
    (stack lin z)ᵀ * stack anti w = anti (gram z w) := by
  simp only [stack, LinearMap.coe_mk, AddHom.coe_mk, transpose_fromRows, fromCols_mul_fromRows,
    lin_transpose, lin_anti, gram, map_add]

private lemma stack_cross' (z w : Block) :
    (stack anti w)ᵀ * stack lin z = anti (conj (gram w z)) := by
  rw [← gram_flip, ← anti_transpose (gram z w)]
  rw [← stack_cross, transpose_mul, transpose_transpose]

private lemma stack_mul (z : Block) (a : ℂ) :
    stack lin z * lin a = stack lin (a • z) := by
  simp only [stack, LinearMap.coe_mk, AddHom.coe_mk, fromRows_mul, lin_mul,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_comm a]

private lemma stack_anti (z : Block) (a : ℂ) :
    stack lin z * anti a = stack anti (a • z) := by
  simp only [stack, LinearMap.coe_mk, AddHom.coe_mk, fromRows_mul, lin_anti,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_comm a]

private lemma stack_anti_mul (z : Block) (a : ℂ) :
    stack anti z * lin a = stack anti (conj a • z) := by
  simp only [stack, LinearMap.coe_mk, AddHom.coe_mk, fromRows_mul, anti_lin,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_comm (conj a)]

section Packing

variable {i j k l p q : Type}

private def pack (A : Matrix i j ℝ) (B : Matrix k l ℝ) : Matrix (i ⊕ k) (j ⊕ l) ℝ :=
  fromBlocks A 0 0 B

private lemma pack_mul [Fintype j] [Fintype l] (A : Matrix i j ℝ) (B : Matrix k l ℝ)
    (C : Matrix j p ℝ) (D : Matrix l q ℝ) :
    pack A B * pack C D = pack (A * C) (B * D) := by
  simp [pack, fromBlocks_multiply]

private lemma pack_transpose (A : Matrix i j ℝ) (B : Matrix k l ℝ) :
    (pack A B)ᵀ = pack Aᵀ Bᵀ := by simp [pack, fromBlocks_transpose]

private lemma pack_add (A C : Matrix i j ℝ) (B D : Matrix k l ℝ) :
    pack A B + pack C D = pack (A + C) (B + D) := by simp [pack, fromBlocks_add]

private lemma pack_sub (A C : Matrix i j ℝ) (B D : Matrix k l ℝ) :
    pack A B - pack C D = pack (A - C) (B - D) := by
  simp [pack, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

private lemma pack_smul (a : ℝ) (A : Matrix i j ℝ) (B : Matrix k l ℝ) :
    a • pack A B = pack (a • A) (a • B) := by simp [pack, fromBlocks_smul]

private lemma pack_trace [Fintype i] [Fintype k] (A : Matrix i i ℝ) (B : Matrix k k ℝ) :
    trace (pack A B) = trace A + trace B := by
  simp [trace, pack, Fintype.sum_sum_type]

end Packing

private def tailId (m r : ℕ) : Matrix (Fin m ⊕ Fin r) (Fin m) ℝ := fromRows 1 0

private lemma tail_gram (m r : ℕ) : (tailId m r)ᵀ * tailId m r = 1 := by
  simp [tailId, transpose_fromRows, fromCols_mul_fromRows]

/-- Pad the moving blocks with the fixed identity columns and zero rows. -/
def frame (m r : ℕ) (z : Block) : Mat m r := pack (stack lin z) (tailId m r)

private def pad (m r : ℕ) (ρ : ℂ →ₗ[ℝ] Two) : Block →ₗ[ℝ] Mat m r where
  toFun z := pack (stack ρ z) 0
  map_add' z w := by simp [pack_add]
  map_smul' c z := by simp [pack_smul]

def tangent (m r : ℕ) : Block →L[ℝ] Mat m r := (pad m r lin).toContinuousLinearMap

def reflected (m r : ℕ) : Block →L[ℝ] Mat m r := (pad m r anti).toContinuousLinearMap

private lemma tangent_apply (m r : ℕ) (z : Block) :
    tangent m r z = pack (stack lin z) 0 := rfl

private lemma reflected_apply (m r : ℕ) (z : Block) :
    reflected m r z = pack (stack anti z) 0 := rfl

variable {m r : ℕ}

/-- The canonical metric evaluated on a velocity twice. -/
def canonicalSq (X D : Mat m r) : ℝ :=
  trace (Dᵀ * D) - (1 / 2 : ℝ) * trace ((Xᵀ * D)ᵀ * (Xᵀ * D))

/-- The extrinsic canonical Stiefel geodesic equation, solved for `D'`. -/
def matrixAcceleration (X D : Mat m r) : Mat m r :=
  D * (Xᵀ * D) - X * (Dᵀ * D + (Xᵀ * D) * (Xᵀ * D))

/-- Right side of the parallel equation under `XᵀW = 0` and `WᵀD = DᵀW`. -/
def matrixParallelRhs (X D W : Mat m r) : Mat m r :=
  (1 / 2 : ℝ) • (W * (Xᵀ * D)) - X * (Wᵀ * D)

lemma frame_orthonormal (m r : ℕ) (z : Block) (hz : gram z z = 1) :
    (frame m r z)ᵀ * frame m r z = 1 := by
  rw [frame, pack_transpose, pack_mul, stack_gram, hz, lin_one, tail_gram]
  exact fromBlocks_one

lemma reflected_horizontal (m r : ℕ) (z w : Block) (hw : gram z w = 0) :
    (frame m r z)ᵀ * reflected m r w = 0 := by
  rw [frame, reflected_apply, pack_transpose, pack_mul, stack_cross, hw, map_zero, Matrix.mul_zero]
  exact fromBlocks_zero

lemma reflected_symmetric (m r : ℕ) (d w : Block) :
    (reflected m r w)ᵀ * tangent m r d = (tangent m r d)ᵀ * reflected m r w := by
  simp only [reflected_apply, tangent_apply, pack_transpose, pack_mul, stack_cross, stack_cross',
    ← gram_flip]

private lemma trace_lin (z : ℂ) : trace (lin z) = 2 * z.re := by
  rw [trace_fin_two, two_mul]
  rfl

lemma canonicalSq_frame (m r : ℕ) (z d : Block) :
    canonicalSq (frame m r z) (tangent m r d) = speedSq z d := by
  simp only [canonicalSq, frame, tangent_apply, pack_transpose, pack_mul, stack_gram,
    Matrix.transpose_zero, Matrix.mul_zero, lin_transpose, lin_mul, pack_trace, trace_lin,
    Matrix.trace_zero, add_zero, speedSq, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

lemma matrixAcceleration_frame (m r : ℕ) (z d : Block) :
    matrixAcceleration (frame m r z) (tangent m r d) = tangent m r (acceleration z d) := by
  simp only [matrixAcceleration, frame, tangent_apply, pack_transpose, pack_mul, stack_gram,
    Matrix.transpose_zero, Matrix.mul_zero, lin_mul, pack_add, pack_sub, add_zero, sub_zero,
    ← map_add, stack_mul, acceleration, sq, map_sub]

private lemma half_smul (a : ℂ) (z : Block) :
    (1 / 2 : ℝ) • (a • z) = (a / 2) • z := by
  rw [← smul_assoc, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    show (1 : ℂ) / 2 * a = a / 2 by ring]

lemma matrixParallelRhs_frame (m r : ℕ) (z d w : Block) :
    matrixParallelRhs (frame m r z) (tangent m r d) (reflected m r w) =
      reflected m r (parallelRhs z d w) := by
  simp only [matrixParallelRhs, frame, tangent_apply, reflected_apply, pack_transpose, pack_mul,
    stack_gram, stack_cross', Matrix.mul_zero, Matrix.transpose_zero, stack_anti_mul, stack_anti,
    pack_smul, pack_sub, smul_zero, sub_zero, ← map_smul, half_smul, parallelRhs, map_sub]

lemma deriv_frame {f : ℝ → Block} {f' : Block} {t : ℝ} (h : HasDerivAt f f' t) (m r : ℕ) :
    HasDerivAt (fun y => frame m r (f y)) (tangent m r f') t := by
  have hd := ((tangent m r).hasFDerivAt.comp_hasDerivAt t h).add_const (frame m r 0)
  simp only [Function.comp_apply, frame, tangent_apply, map_zero, pack_add, zero_add, add_zero] at hd
  exact hd

def path (m r : ℕ) (u v g q t : ℝ) : Mat m r := frame m r (gamma u v g q t)
def speedVector (m r : ℕ) (u v g q t : ℝ) : Mat m r := tangent m r (velocity u v g q t)
def field (m r : ℕ) (u v g q t : ℝ) : Mat m r := reflected m r (eta u v g q t)

/-- Real matrix form of the explicit two-point solution and its parallel field.
The last three identities select the entries in equation (3.1). -/
structure MatrixCertificate (m r : ℕ) (u v g q ε s : ℝ) : Prop where
  stiefel : ∀ t, (path m r u v g q t)ᵀ * path m r u v g q t = 1
  initial : path m r u v g q 0 = frame m r (1, 0)
  terminal : path m r u v g q 1 = frame m r (endpoint ε s)
  derivative : ∀ t, HasDerivAt (path m r u v g q) (speedVector m r u v g q t) t
  geodesic : ∀ t, HasDerivAt (speedVector m r u v g q)
    (matrixAcceleration (path m r u v g q t) (speedVector m r u v g q t)) t
  speed : ∀ t, canonicalSq (path m r u v g q t) (speedVector m r u v g q t) =
    2 * (v ^ 2 + (g * v) ^ 2)
  vertical : ∃ A : Matrix (Cols m) (Cols m) ℝ, Aᵀ = -A ∧
    ∀ t, (path m r u v g q t)ᵀ * speedVector m r u v g q t = A
  field_initial : field m r u v g q 0 = reflected m r (0, 1)
  horizontal : ∀ t, (path m r u v g q t)ᵀ * field m r u v g q t = 0
  symmetric : ∀ t, (field m r u v g q t)ᵀ * speedVector m r u v g q t =
    (speedVector m r u v g q t)ᵀ * field m r u v g q t
  parallel : ∀ t, HasDerivAt (field m r u v g q)
    (matrixParallelRhs (path m r u v g q t) (speedVector m r u v g q t)
      (field m r u v g q t)) t
  log_entry : speedVector m r u v g q 0 row2 col1 = -2 * g * v
  mid_entry : path m r u v g q (1 / 2) row3 col1 =
    -q * Real.sin (v / 2) * Real.cos ((u + s) / 2)
  transport_entry : field m r u v g q 1 row3 col1 = Real.cos ε * Real.cos u

theorem Certificate.matrices {u v g q ε s : ℝ} (h : Certificate u v g q ε s) (m r : ℕ) :
    MatrixCertificate m r u v g q ε s where
  stiefel t := frame_orthonormal m r _ (h.frame t)
  initial := congrArg (Active.frame m r) h.initial
  terminal := congrArg (Active.frame m r) h.terminal
  derivative t := deriv_frame (h.derivative t) m r
  geodesic t := by
    unfold path speedVector
    rw [matrixAcceleration_frame]
    exact (tangent m r).hasFDerivAt.comp_hasDerivAt t (h.geodesic t)
  speed t := (canonicalSq_frame m r _ _).trans (h.speed t)
  vertical := by
    obtain ⟨A, ha, hc⟩ := h.vertical
    refine ⟨pack (lin A) 0, ?_, ?_⟩
    · rw [pack_transpose, lin_transpose, ha, map_neg, Matrix.transpose_zero]
      simp [pack, fromBlocks_neg]
    · intro t
      rw [path, speedVector, Active.frame, tangent_apply, pack_transpose, pack_mul, stack_gram,
        hc t, Matrix.mul_zero]
  field_initial := congrArg (reflected m r) h.field_initial
  horizontal t := reflected_horizontal m r _ _ (h.field_horizontal t)
  symmetric _ := reflected_symmetric m r _ _
  parallel t := by
    unfold path speedVector field
    rw [matrixParallelRhs_frame]
    exact (reflected m r).hasFDerivAt.comp_hasDerivAt t (h.parallel t)
  log_entry := h.log_entry
  mid_entry := h.mid_entry
  transport_entry := h.transport_entry

/-- Each input coordinate belongs to the span of `1`, `cos s` and `sin s`. -/
theorem endpoint_elementary (ε : ℝ) (i : Rows m r) (j : Cols m) :
    ∃ a b c : ℝ, ∀ s : ℝ, frame m r (endpoint ε s) i j =
      a + b * Real.cos s + c * Real.sin s := by
  let R : Block := (Real.cos ε, -↑(Real.sin ε))
  let S : Block := (-↑(Real.cos ε) * Complex.I, ↑(Real.sin ε) * Complex.I)
  refine ⟨frame m r 0 i j, tangent m r R i j, tangent m r S i j, fun s => ?_⟩
  have he : endpoint ε s = Real.cos s • R + Real.sin s • S := by
    apply Prod.ext <;>
      simp only [R, S, endpoint, rot_euler, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul] <;> ring
  have hp : frame m r (endpoint ε s) =
      frame m r 0 + Real.cos s • tangent m r R + Real.sin s • tangent m r S := by
    rw [he, frame, frame, tangent_apply, tangent_apply]
    simp only [map_add, map_smul, map_zero, pack_smul, pack_add, smul_zero, add_zero, zero_add]
  rw [hp]
  simp [mul_comm]

theorem endpoint_analytic (ε : ℝ) (i : Rows m r) (j : Cols m) (t : ℝ) :
    AnalyticAt ℝ (fun s => frame m r (endpoint ε s) i j) t := by
  obtain ⟨a, b, c, h⟩ := endpoint_elementary ε i j
  simp_rw [h]
  exact (analyticAt_const.add (analyticAt_const.mul Real.analyticAt_cos)).add
    (analyticAt_const.mul Real.analyticAt_sin)

theorem dimensions {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    Fintype.card (Cols (k - 2)) = k ∧ Fintype.card (Rows (k - 2) (n - k - 2)) = n := by
  simp only [Cols, Rows, Fintype.card_sum, Fintype.card_fin]
  omega

end Stiefel.Active
