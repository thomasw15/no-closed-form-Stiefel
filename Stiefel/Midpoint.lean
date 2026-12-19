import Stiefel.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Recovering the inverse variable from the midpoint entry -/

namespace Stiefel
open Real

private theorem midpoint_real {ε s u v g q : ℝ} (h : BranchAt ε s u v g q) :
    4 * (-q * sin (v / 2) * cos ((u + s) / 2)) ^ 2 * (2 + cos ε * (2 * cos u)) =
      (1 - cos ε ^ 2) * (2 + 2 * cos (u + s)) := by
  have hv : 2 + cos ε * (2 * cos u) = 4 * cos (v / 2) ^ 2 := by
    rw [Real.cos_sq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), h.cosv]
    ring
  have hu : 2 + 2 * cos (u + s) = 4 * cos ((u + s) / 2) ^ 2 := by
    rw [Real.cos_sq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hs : 1 - cos ε ^ 2 = (q * (2 * sin (v / 2) * cos (v / 2))) ^ 2 := by
    rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), h.qsin]
    linarith [sin_sq_add_cos_sq ε]
  rw [hv, hu, hs]
  ring

open Complex in
theorem phase_cos (u : ℝ) :
    Complex.exp (I * (u : ℂ)) + (Complex.exp (I * (u : ℂ)))⁻¹ =
      (↑(2 * Real.cos u) : ℂ) := by
  rw [← Complex.exp_neg, mul_comm I, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos]
  ring

/-- The quadratic from the proof of Theorem 3.1, without any choice of square root. -/
theorem midpoint_equation {ε s u v g q : ℝ} (h : BranchAt ε s u v g q) :
    let c : ℂ := Real.cos ε
    let m : ℂ := ↑(-q * Real.sin (v / 2) * Real.cos ((u + s) / 2))
    let x := Complex.exp (Complex.I * (u : ℂ))
    let z := Complex.exp (Complex.I * (s : ℂ))
    (4 * c * m ^ 2 - (1 - c ^ 2) * z) * x ^ 2 + (8 * m ^ 2 - 2 * (1 - c ^ 2)) * x +
      (4 * c * m ^ 2 - (1 - c ^ 2) * z⁻¹) = 0 := by
  intro c m x z
  have h1 : x + x⁻¹ = (↑(2 * Real.cos u) : ℂ) := phase_cos u
  have h2 : x * z + (x * z)⁻¹ = (↑(2 * Real.cos (u + s)) : ℂ) := by
    unfold x z
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    exact phase_cos _
  have e : 4 * m ^ 2 * (2 + c * (x + x⁻¹)) = (1 - c ^ 2) * (2 + (x * z + (x * z)⁻¹)) := by
    rw [h1, h2]
    unfold c m
    exact_mod_cast midpoint_real h
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  rw [mul_inv] at e
  have he : 1 = x * x⁻¹ := (mul_inv_cancel₀ hx).symm
  linear_combination x * e +
    (4 * c * m ^ 2 - (1 - c ^ 2) * z⁻¹) * he

end Stiefel
