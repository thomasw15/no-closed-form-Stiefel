import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The active blocks in the Stiefel example

Identify a complex number `a + b I` with the real matrix `a 1 + b J`.
The two components of a `Block` are the top and bottom active blocks
of a frame. For the transported field each block has the additional
right factor `diag(1, -1)`, which acts by complex conjugation. The other
columns of the frame are constant and all inactive velocity entries vanish.

The proof works in a moving orthonormal basis. Its differential equations
are first order. Differentiating the first equation again gives the
canonical geodesic equation. The second equation supplies the parallel field.
-/

noncomputable section

namespace Stiefel.Active

open Complex
open scoped ComplexConjugate

abbrev Block := ℂ × ℂ

/-- The real transpose product of two complex-linear block columns. -/
def gram (z w : Block) : ℂ := conj z.1 * w.1 + conj z.2 * w.2

/-- The squared canonical Stiefel norm. The real trace of a complex scalar
is twice its real part. -/
def speedSq (z d : Block) : ℝ :=
  (2 * gram d d - conj (gram z d) * gram z d).re

/-- The canonical geodesic equation, solved for the acceleration. -/
def acceleration (z d : Block) : Block :=
  gram z d • d - (gram d d + gram z d ^ 2) • z

/-- Equation for a horizontal field with the reflection on the right.
The product of its transpose with the velocity is automatically symmetric. -/
def parallelRhs (z d w : Block) : Block :=
  (conj (gram z d) / 2) • w - conj (gram w d) • z

/-- Rotation by a real angle. -/
def rot (t : ℝ) : ℂ := Complex.exp (t * I)

@[simp] lemma rot_zero : rot 0 = 1 := by simp [rot]

lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  simp only [rot, ofReal_add, add_mul, Complex.exp_add]

lemma conj_rot (t : ℝ) : conj (rot t) = rot (-t) := by
  simp [rot, ← Complex.exp_conj]

lemma rot_unit (t : ℝ) : rot (-t) * rot t = 1 := by
  rw [← rot_add, neg_add_cancel, rot_zero]

lemma rot_re (t : ℝ) : (rot t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t

lemma rot_euler (t : ℝ) : rot t = Real.cos t + Real.sin t * I := by
  simp only [rot, Complex.exp_mul_I, ofReal_cos, ofReal_sin]

def endpoint (ε s : ℝ) : Block :=
  (Real.cos ε * rot (-s), -↑(Real.sin ε) * rot (-s))

/-- Formula (geo-expand) in real angles `x = exp(iu)`, `f = exp(iv)`. -/
def gamma (u v g q t : ℝ) : Block :=
  ((↑(Real.cos (v * t)) - ↑g * ↑(Real.sin (v * t)) * I) * rot (-g * v * t),
   -↑q * ↑(Real.sin (v * t)) * rot (-u) * rot (-g * v * t))

/-- Coefficients before the constant reflection `diag(1, -1)`. -/
def eta (u v g q t : ℝ) : Block :=
  (↑q * ↑(Real.sin (v * t)) * rot u,
   ↑(Real.cos (v * t)) + ↑g * ↑(Real.sin (v * t)) * I)

private def a (v g : ℝ) : ℂ := -↑g * ↑v * I
private def b (u v g q t : ℝ) : ℂ := -↑q * ↑v * rot (-u) * rot (-g * v * t)

def velocity (u v g q t : ℝ) : Block :=
  (2 * a v g) • gamma u v g q t + b u v g q t • eta u v g q t

private def etaVelocity (u v g q t : ℝ) : Block :=
  (-a v g) • eta u v g q t - conj (b u v g q t) • gamma u v g q t

variable {u v g q t ε s : ℝ}

private lemma unit_cast (hn : g ^ 2 + q ^ 2 = 1) : (↑g : ℂ) ^ 2 + (↑q : ℂ) ^ 2 = 1 := by
  exact_mod_cast hn

private lemma trig_cast (r : ℝ) :
    (↑(Real.sin r) : ℂ) ^ 2 + (↑(Real.cos r) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq r

lemma gamma_unit (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    gram (gamma u v g q t) (gamma u v g q t) = 1 := by
  simp only [gram, gamma, map_mul, map_neg, map_sub, Complex.conj_ofReal,
    Complex.conj_I, conj_rot, neg_neg]
  have hr := rot_unit (-g * v * t)
  have he := rot_unit u
  let C : ℂ := Real.cos (v * t)
  let S : ℂ := Real.sin (v * t)
  linear_combination
    (C ^ 2 - g ^ 2 * S ^ 2 * I ^ 2 + q ^ 2 * S ^ 2 * rot u * rot (-u)) * hr +
    q ^ 2 * S ^ 2 * he - g ^ 2 * S ^ 2 * Complex.I_sq + S ^ 2 * unit_cast hn +
    trig_cast (v * t)

lemma eta_unit (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    gram (eta u v g q t) (eta u v g q t) = 1 := by
  simp only [gram, eta, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, conj_rot]
  let S : ℂ := Real.sin (v * t)
  linear_combination
    q ^ 2 * S ^ 2 * rot_unit u - g ^ 2 * S ^ 2 * Complex.I_sq +
    S ^ 2 * unit_cast hn + trig_cast (v * t)

lemma horizontal (u v g q t : ℝ) :
    gram (gamma u v g q t) (eta u v g q t) = 0 := by
  simp only [gram, gamma, eta, map_mul, map_neg, map_sub, Complex.conj_ofReal,
    Complex.conj_I, conj_rot, neg_neg]
  ring

private lemma deriv_rot (v g t : ℝ) :
    HasDerivAt (fun r : ℝ => rot (-g * v * r)) (rot (-g * v * t) * a v g) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-g * v)).ofReal_comp).mul_const I).cexp
  simpa only [rot, a, mul_one, ofReal_mul, ofReal_neg] using h

private lemma deriv_b (u v g q t : ℝ) :
    HasDerivAt (b u v g q) (a v g * b u v g q t) t := by
  apply ((deriv_rot v g t).const_mul (-↑q * ↑v * rot (-u))).congr_deriv
  unfold b
  ring

lemma deriv_gamma (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    HasDerivAt (gamma u v g q) (velocity u v g q t) t := by
  have h := (hasDerivAt_id' t).const_mul v
  have h₁ := (h.cos.ofReal_comp.sub ((h.sin.ofReal_comp.const_mul (g : ℂ)).mul_const I)).fun_mul
    (deriv_rot v g t)
  have h₂ := ((h.sin.ofReal_comp.const_mul (-(q : ℂ))).mul_const (rot (-u))).fun_mul
    (deriv_rot v g t)
  apply (h₁.prodMk h₂).congr_deriv
  apply Prod.ext <;>
    simp only [velocity, gamma, eta, a, b, ofReal_neg, ofReal_mul, mul_one,
      Pi.sub_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination
      rot (-g * v * t) * (v : ℂ) * ↑(Real.sin (v * t)) *
        (unit_cast hn - (g : ℂ) ^ 2 * Complex.I_sq + (q : ℂ) ^ 2 * rot_unit u)
  · ring

private lemma deriv_eta (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    HasDerivAt (eta u v g q) (etaVelocity u v g q t) t := by
  have h := (hasDerivAt_id' t).const_mul v
  have h₁ := (h.sin.ofReal_comp.const_mul (q : ℂ)).mul_const (rot u)
  have h₂ := h.cos.ofReal_comp.add ((h.sin.ofReal_comp.const_mul (g : ℂ)).mul_const I)
  apply (h₁.prodMk h₂).congr_deriv
  apply Prod.ext <;>
    simp only [etaVelocity, eta, gamma, a, b, ofReal_neg, ofReal_mul, mul_one,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul,
      map_neg, Complex.conj_ofReal, conj_rot, neg_neg]
  · linear_combination
      -(q : ℂ) * ↑v * rot u * (↑(Real.cos (v * t)) - ↑g * ↑(Real.sin (v * t)) * I) *
        rot_unit (-g * v * t)
  · linear_combination
      (v : ℂ) * ↑(Real.sin (v * t)) *
        (unit_cast hn - (g : ℂ) ^ 2 * Complex.I_sq + (q : ℂ) ^ 2 * rot_unit u +
          (q : ℂ) ^ 2 * rot u * rot (-u) * rot_unit (-g * v * t))

private lemma conj_a (v g : ℝ) : conj (a v g) = -a v g := by
  simp [a]

private lemma norm_b (u v g q t : ℝ) :
    conj (b u v g q t) * b u v g q t = (↑q : ℂ) ^ 2 * (↑v : ℂ) ^ 2 := by
  simp only [b, map_mul, map_neg, Complex.conj_ofReal, conj_rot, neg_neg]
  linear_combination
    (q : ℂ) ^ 2 * (v : ℂ) ^ 2 *
      (rot_unit u + rot u * rot (-u) * rot_unit (-g * v * t))

lemma gram_flip (z w : Block) : gram w z = conj (gram z w) := by
  simp only [gram, map_add, map_mul, starRingEnd_self_apply]
  ring

private lemma gram_sum (z w r : Block) (a b : ℂ) :
    gram z (a • w + b • r) = a * gram z w + b * gram z r := by
  simp only [gram, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma gram_vertical (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    gram (gamma u v g q t) (velocity u v g q t) = 2 * a v g := by
  rw [velocity, gram_sum, gamma_unit hn, horizontal]
  ring

private lemma gram_lateral (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    gram (eta u v g q t) (velocity u v g q t) = b u v g q t := by
  rw [velocity, gram_sum, gram_flip (gamma ..) (eta ..), horizontal, eta_unit hn, map_zero]
  ring

private lemma gram_velocity (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    gram (velocity u v g q t) (velocity u v g q t) =
      conj (b u v g q t) * b u v g q t - (2 * a v g) ^ 2 := by
  conv_lhs =>
    rhs
    unfold velocity
  rw [gram_sum, gram_flip (gamma ..) (velocity ..), gram_flip (eta ..) (velocity ..),
    gram_vertical hn, gram_lateral hn, map_mul, conj_a, map_ofNat]
  ring

lemma speed (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    speedSq (gamma u v g q t) (velocity u v g q t) = 2 * (v ^ 2 + (g * v) ^ 2) := by
  unfold speedSq
  rw [gram_vertical hn, gram_velocity hn, norm_b, map_mul, conj_a, map_ofNat]
  suffices h : (2 * ((q : ℂ) ^ 2 * (v : ℂ) ^ 2 - (2 * a v g) ^ 2) -
      2 * -a v g * (2 * a v g)) = ↑(2 * (v ^ 2 + (g * v) ^ 2) : ℝ) by
    rw [h, ofReal_re]
  simp only [a, ofReal_mul, ofReal_add, ofReal_pow, ofReal_ofNat]
  linear_combination
    2 * (v : ℂ) ^ 2 * unit_cast hn - 4 * (g : ℂ) ^ 2 * (v : ℂ) ^ 2 * Complex.I_sq

lemma parallel (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    HasDerivAt (eta u v g q)
      (parallelRhs (gamma u v g q t) (velocity u v g q t) (eta u v g q t)) t := by
  rw [parallelRhs, gram_vertical hn, gram_lateral hn, map_mul, conj_a, map_ofNat,
    show 2 * -a v g / 2 = -a v g by ring]
  exact deriv_eta hn u v t

lemma geodesic (hn : g ^ 2 + q ^ 2 = 1) (u v t : ℝ) :
    HasDerivAt (velocity u v g q)
      (acceleration (gamma u v g q t) (velocity u v g q t)) t := by
  have h := ((deriv_gamma hn u v t).const_smul (2 * a v g)).add
    ((deriv_b u v g q t).smul (deriv_eta hn u v t))
  apply h.congr_deriv
  rw [acceleration, gram_vertical hn, gram_velocity hn, sub_add_cancel]
  apply Prod.ext <;>
    simp only [etaVelocity, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma gamma_zero (u v g q : ℝ) : gamma u v g q 0 = (1, 0) := by
  simp [gamma]

lemma eta_zero (u v g q : ℝ) : eta u v g q 0 = (0, 1) := by
  simp [eta]

lemma velocity_zero (u v g q : ℝ) :
    velocity u v g q 0 = (-2 * ↑g * ↑v * I, -↑q * ↑v * rot (-u)) := by
  apply Prod.ext <;> simp [velocity, gamma_zero, eta_zero, a, b]
  ring

lemma initial_entry (u v g q : ℝ) : (velocity u v g q 0).1.im = -2 * g * v := by
  rw [velocity_zero]
  simp

lemma midpoint_entry (hu : s = u + g * v) (q : ℝ) :
    (gamma u v g q (1 / 2)).2.re = -q * Real.sin (v / 2) * Real.cos ((u + s) / 2) := by
  simp only [gamma, mul_assoc, ← rot_add]
  rw [show -u + -g * (v * (1 / 2)) = -((u + s) / 2) by rw [hu]; ring,
    show v * (1 / 2) = v / 2 by ring]
  simp only [mul_re, ofReal_re, ofReal_im, neg_re, neg_im, neg_zero, zero_mul, sub_zero,
    rot_re, Real.cos_neg]

lemma gamma_one (hu : s = u + g * v) (hc : Real.cos v = Real.cos ε * Real.cos u)
    (hg : g * Real.sin v = Real.cos ε * Real.sin u) (hq : q * Real.sin v = Real.sin ε) :
    gamma u v g q 1 = endpoint ε s := by
  have he : rot (-s) = rot (-u) * rot (-g * v) := by
    rw [← rot_add, hu, neg_add, neg_mul]
  have he' : rot (-u) = ↑(Real.cos u) - ↑(Real.sin u) * I := by
    rw [rot_euler, Real.cos_neg, Real.sin_neg, ofReal_neg, neg_mul, sub_eq_add_neg]
  have hg' : (g : ℂ) * ↑(Real.sin v) = ↑(Real.cos ε) * ↑(Real.sin u) := by
    exact_mod_cast hg
  have hq' : (q : ℂ) * ↑(Real.sin v) = ↑(Real.sin ε) := by exact_mod_cast hq
  simp only [gamma, endpoint, mul_one, he, he', hc, ofReal_mul, hg', neg_mul, hq']
  apply Prod.ext <;> dsimp <;> ring

lemma eta_one (hc : Real.cos v = Real.cos ε * Real.cos u)
    (hg : g * Real.sin v = Real.cos ε * Real.sin u) (hq : q * Real.sin v = Real.sin ε) :
    eta u v g q 1 = (↑(Real.sin ε) * rot u, ↑(Real.cos ε) * rot u) := by
  have hg' : (g : ℂ) * ↑(Real.sin v) = ↑(Real.cos ε) * ↑(Real.sin u) := by
    exact_mod_cast hg
  have hq' : (q : ℂ) * ↑(Real.sin v) = ↑(Real.sin ε) := by exact_mod_cast hq
  simp only [eta, mul_one, hc, ofReal_mul, hg', hq', rot_euler]
  apply Prod.ext <;> dsimp
  ring

/-- All identities used to read off the four scalar witnesses from the
geodesic and its parallel field. This certificate concerns solutions of
the differential equations. Minimality is a separate local issue. -/
structure Certificate (u v g q ε s : ℝ) : Prop where
  frame : ∀ t, gram (gamma u v g q t) (gamma u v g q t) = 1
  initial : gamma u v g q 0 = (1, 0)
  terminal : gamma u v g q 1 = endpoint ε s
  derivative : ∀ t, HasDerivAt (gamma u v g q) (velocity u v g q t) t
  geodesic : ∀ t, HasDerivAt (velocity u v g q)
    (acceleration (gamma u v g q t) (velocity u v g q t)) t
  speed : ∀ t, speedSq (gamma u v g q t) (velocity u v g q t) = 2 * (v ^ 2 + (g * v) ^ 2)
  field_initial : eta u v g q 0 = (0, 1)
  field_horizontal : ∀ t, gram (gamma u v g q t) (eta u v g q t) = 0
  parallel : ∀ t, HasDerivAt (eta u v g q)
    (parallelRhs (gamma u v g q t) (velocity u v g q t) (eta u v g q t)) t
  log_entry : (velocity u v g q 0).1.im = -2 * g * v
  mid_entry : (gamma u v g q (1 / 2)).2.re = -q * Real.sin (v / 2) * Real.cos ((u + s) / 2)
  transport_entry : (eta u v g q 1).2.re = Real.cos ε * Real.cos u

theorem certificate (hu : s = u + g * v) (hn : g ^ 2 + q ^ 2 = 1)
    (hc : Real.cos v = Real.cos ε * Real.cos u)
    (hg : g * Real.sin v = Real.cos ε * Real.sin u) (hq : q * Real.sin v = Real.sin ε) :
    Certificate u v g q ε s where
  frame := gamma_unit hn u v
  initial := gamma_zero u v g q
  terminal := gamma_one hu hc hg hq
  derivative := deriv_gamma hn u v
  geodesic := geodesic hn u v
  speed := speed hn u v
  field_initial := eta_zero u v g q
  field_horizontal := horizontal u v g q
  parallel := parallel hn u v
  log_entry := initial_entry u v g q
  mid_entry := midpoint_entry hu q
  transport_entry := by
    rw [eta_one hc hg hq]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, rot_re]

/-- The skew vertical velocity is constant along the geodesic. -/
theorem Certificate.vertical {u v g q ε s : ℝ} (h : Certificate u v g q ε s) :
    ∃ A : ℂ, conj A = -A ∧ ∀ t, gram (gamma u v g q t) (velocity u v g q t) = A := by
  refine ⟨2 * a v g, by rw [map_mul, map_ofNat, conj_a, mul_neg], fun t => ?_⟩
  rw [velocity, gram_sum, h.frame t, Active.horizontal]
  ring

end Stiefel.Active
