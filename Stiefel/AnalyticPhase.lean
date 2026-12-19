import Stiefel.Germs
import Stiefel.Midpoint
import Stiefel.Phase

/-!
# The phase and observables as concrete meromorphic germs

All equalities in this file are local identities in the real variable `s`.
The exponential variables are the unit complex numbers `exp(i u)` and `exp(i v)`.
-/

noncomputable section
namespace Stiefel

open Filter Real
open scoped Topology

namespace Mero

variable {f : ℝ → ℝ}

theorem ofReal_analytic (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun s => (f s : ℂ)) 0 := (Complex.ofRealCLM.analyticAt _).comp hf

/-- Regard a real-valued analytic function as a complex meromorphic germ. -/
def realGerm (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) : Mero :=
  ofAnalytic _ (ofReal_analytic hf)

theorem D_realGerm (hf : AnalyticAt ℝ f 0) :
    D (realGerm f hf) = realGerm (deriv f) hf.deriv := by
  unfold realGerm
  rw [D_ofAnalytic]
  apply ofAnalytic_eq_iff.mpr
  filter_upwards [hf.eventually_analyticAt] with s hs
  exact hs.differentiableAt.hasDerivAt.ofReal_comp.deriv

theorem D_realGerm_ne (hf : AnalyticAt ℝ f 0) (hne : deriv f 0 ≠ 0) :
    D (realGerm f hf) ≠ 0 := by
  rw [D_realGerm]
  exact ofAnalytic_ne_zero (Complex.ofReal_ne_zero.mpr hne)

theorem imaginary_analytic (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun s => Complex.I * (f s : ℂ)) 0 :=
  analyticAt_const.mul (ofReal_analytic hf)

/-- The germ of `exp(i f)`. -/
def unitGerm (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) : Mero :=
  ofAnalytic (fun s => Complex.exp (Complex.I * (f s : ℂ)))
    (analyticAt_cexp.restrictScalars.comp (imaginary_analytic hf))

theorem unitGerm_ne (hf : AnalyticAt ℝ f 0) : unitGerm f hf ≠ 0 :=
  ofAnalytic_ne_zero (Complex.exp_ne_zero _)

theorem D_unitGerm (hf : AnalyticAt ℝ f 0) :
    D (unitGerm f hf) = unitGerm f hf * D (C Complex.I * realGerm f hf) := by
  change D (unitGerm f hf) =
    unitGerm f hf * D (ofAnalytic _ (imaginary_analytic hf))
  rw [D_ofAnalytic]
  unfold unitGerm
  rw [D_ofAnalytic, ← ofAnalytic_mul]
  apply ofAnalytic_eq_iff.mpr
  filter_upwards [(imaginary_analytic hf).eventually_analyticAt] with s hs
  exact hs.differentiableAt.hasDerivAt.cexp.deriv

theorem D_unitGerm_ne (hf : AnalyticAt ℝ f 0) (hne : deriv f 0 ≠ 0) :
    D (unitGerm f hf) ≠ 0 := by
  rw [D_unitGerm, Derivation.leibniz, D_C, smul_zero, add_zero, smul_eq_mul]
  exact mul_ne_zero (unitGerm_ne hf)
    (mul_ne_zero ((map_ne_zero_iff C C.injective).mpr Complex.I_ne_zero)
      (D_realGerm_ne hf hne))

end Mero

namespace Branch

open Mero

variable {ε : ℝ} (b : Branch ε)

theorem nonzero_derivatives (hε : 0 < ε) (hπ : ε < π / 2) :
    deriv b.u 0 ≠ 0 ∧ deriv b.g 0 ≠ 0 := by
  have du := b.au.differentiableAt.hasDerivAt
  have dv := b.av.differentiableAt.hasDerivAt
  have dg := b.ag.differentiableAt.hasDerivAt
  have h₁ : 1 = deriv b.u 0 + deriv b.g 0 * ε := by
    have h := (hasDerivAt_id' (0 : ℝ)).unique
      ((du.add (dg.mul dv)).congr_of_eventuallyEq (b.near.mono fun _ h => h.phase))
    simpa [b.g_zero, b.v_zero] using h
  have h₂ : deriv b.g 0 * sin ε = cos ε * deriv b.u 0 := by
    have h := (dg.mul dv.sin).unique
      ((du.sin.const_mul (cos ε)).congr_of_eventuallyEq (b.near.mono fun _ h => h.gsin))
    simpa [b.g_zero, b.v_zero, b.u_zero] using h
  have hs := (sin_pos_of_pos_of_lt_pi hε (by linarith)).ne'
  have hc := (cos_pos_of_mem_Ioo (x := ε) ⟨by linarith, hπ⟩).ne'
  constructor
  · intro h
    rw [h, mul_zero] at h₂
    rw [h, (mul_eq_zero.mp h₂).resolve_right hs, zero_mul, add_zero] at h₁
    exact one_ne_zero h₁
  · intro h
    rw [h, zero_mul] at h₂
    rw [h, (mul_eq_zero.mp h₂.symm).resolve_left hc, zero_mul, add_zero] at h₁
    exact one_ne_zero h₁

private theorem phase_sin (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) - (Complex.exp (Complex.I * (t : ℂ)))⁻¹ =
      (2 * (sin t : ℂ)) * Complex.I := by
  rw [← Complex.exp_neg, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

/-- The implicit equation and both logarithmic differential equations,
realized by meromorphic germs of the local inverse. -/
def phase (hε : 0 < ε) (hπ : ε < π / 2) : Phase Mero.D where
  x := unitGerm b.u b.au
  f := unitGerm b.v b.av
  a := C Complex.I * realGerm b.u b.au
  b := C Complex.I * realGerm b.v b.av
  g := realGerm b.g b.ag
  c := C (cos ε)
  r := C Complex.I * realGerm id analyticAt_id
  i := C Complex.I
  z := unitGerm id analyticAt_id
  x_ne := unitGerm_ne _
  f_ne := unitGerm_ne _
  fdiff := by
    have hv : sin (b.v 0) ≠ 0 := b.near.self_of_nhds.sin_ne
    let F := fun s => Complex.exp (Complex.I * (b.v s : ℂ))
    have ha : AnalyticAt ℝ F 0 :=
      analyticAt_cexp.restrictScalars.comp (imaginary_analytic b.av)
    refine ne_zero_of_value (f := fun s => F s - (F s)⁻¹)
      (ha.continuousAt.sub (ha.continuousAt.inv₀ (Complex.exp_ne_zero _))) ?_
    rw [show F 0 - (F 0)⁻¹ = _ from phase_sin (b.v 0)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hv))
      Complex.I_ne_zero
  c_ne := (map_ne_zero_iff C C.injective).mpr (Complex.ofReal_ne_zero.mpr
    (cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩).ne')
  c_sq := by
    rw [← map_pow, ← map_one C, Ne, C.injective.eq_iff]
    have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith)
    have hn : cos ε ^ 2 ≠ 1 := by nlinarith [sin_sq_add_cos_sq ε]
    exact_mod_cast hn
  dc := D_C _
  di := D_C _
  i_ne := (map_ne_zero_iff C C.injective).mpr Complex.I_ne_zero
  dr := by
    rw [Derivation.leibniz, D_C, smul_zero, add_zero, smul_eq_mul, D_realGerm]
    have h : realGerm (deriv (id : ℝ → ℝ)) analyticAt_id.deriv = 1 := by
      refine eq_of_eventually (f := fun s => ((deriv (id : ℝ → ℝ) s : ℝ) : ℂ))
        (g := fun _ => 1) ?_
      exact Eventually.of_forall fun s => by simp
    rw [h, mul_one]
  dx := D_unitGerm_ne b.au (b.nonzero_derivatives hε hπ).1
  dg := D_realGerm_ne b.ag (b.nonzero_derivatives hε hπ).2
  curve := by
    let e := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))
    refine eq_of_eventually (f := fun s => e (b.v s) + (e (b.v s))⁻¹)
      (g := fun s => (cos ε : ℂ) * (e (b.u s) + (e (b.u s))⁻¹)) ?_
    filter_upwards [b.near] with s h
    unfold e
    rw [phase_cos, phase_cos, h.cosv]
    push_cast
    ring
  slope := by
    let e := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))
    refine eq_of_eventually (f := fun s => (b.g s : ℂ) * (e (b.v s) - (e (b.v s))⁻¹))
      (g := fun s => (cos ε : ℂ) * (e (b.u s) - (e (b.u s))⁻¹)) ?_
    filter_upwards [b.near] with s h
    unfold e
    rw [phase_sin, phase_sin]
    have he := congrArg Complex.ofReal h.gsin
    simp only [Complex.ofReal_mul] at he
    linear_combination 2 * Complex.I * he
  inverse := by
    refine eq_of_eventually (f := fun s => Complex.I * (s : ℂ))
      (g := fun s => Complex.I * (b.u s : ℂ) + (b.g s : ℂ) * (Complex.I * (b.v s : ℂ))) ?_
    filter_upwards [b.near] with s h
    have he := congrArg Complex.ofReal h.phase
    push_cast at he
    linear_combination Complex.I * he
  logx := by
    rw [D_unitGerm, mul_div_cancel_left₀ _ (unitGerm_ne _)]
  logf := by
    rw [D_unitGerm, mul_div_cancel_left₀ _ (unitGerm_ne _)]

private theorem sqrt_analytic {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ Real.sqrt t := by
  have hp : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let F := fun y : ℝ => y ^ 2
  have hd : deriv F (Real.sqrt t) ≠ 0 := by
    have h : HasDerivAt F (2 * Real.sqrt t) (Real.sqrt t) := by
      simpa using (hasDerivAt_id' (Real.sqrt t)).fun_pow 2
    rw [h.deriv]
    positivity
  have ha : AnalyticAt ℝ F (Real.sqrt t) := analyticAt_id.pow 2
  have he : F (Real.sqrt t) = t := Real.sq_sqrt ht.le
  suffices h : AnalyticAt ℝ Real.sqrt (F (Real.sqrt t)) by rwa [he] at h
  apply (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp
  apply (analyticAt_id : AnalyticAt ℝ (id : ℝ → ℝ) (Real.sqrt t)).congr
  filter_upwards [lt_mem_nhds hp] with y hy
  exact (Real.sqrt_sq hy.le).symm

/-- The squared speed of the constructed geodesic. -/
def energy (s : ℝ) : ℝ := 2 * (b.v s ^ 2 + (b.g s * b.v s) ^ 2)

theorem energy_analytic : AnalyticAt ℝ b.energy 0 :=
  analyticAt_const.mul ((b.av.pow 2).add ((b.ag.mul b.av).pow 2))

theorem energy_nonneg (s : ℝ) : 0 ≤ b.energy s := by
  unfold energy
  positivity

theorem length_analytic (hε : 0 < ε) : AnalyticAt ℝ (fun s => Real.sqrt (b.energy s)) 0 := by
  have hp : 0 < b.energy 0 := by simp [energy, b.v_zero, b.g_zero]; positivity
  exact (sqrt_analytic hp).comp b.energy_analytic

/-- The `(2,1)` entry of the initial velocity. -/
def velocityGerm : Mero :=
  realGerm (fun s => -2 * b.g s * b.v s) ((analyticAt_const.mul b.ag).mul b.av)

/-- The `(3,1)` entry of the curve at time one half. -/
def midpointGerm : Mero :=
  realGerm (fun s => -b.q s * sin (b.v s / 2) * cos ((b.u s + s) / 2))
    ((b.aq.neg.mul (Real.analyticAt_sin.comp (b.av.div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)))).mul
      (Real.analyticAt_cos.comp ((b.au.add analyticAt_id).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0))))

/-- The length, obtained from the constant squared speed. -/
def distanceGerm (hε : 0 < ε) : Mero :=
  realGerm (fun s => Real.sqrt (b.energy s)) (b.length_analytic hε)

/-- The `(3,1)` entry of the transported vector at time one. -/
def transportGerm : Mero :=
  realGerm (fun s => cos ε * cos (b.u s)) (analyticAt_const.mul (Real.analyticAt_cos.comp b.au))

theorem distance_sq (hε : 0 < ε) : b.distanceGerm hε ^ 2 = realGerm b.energy b.energy_analytic := by
  refine eq_of_eventually (f := fun s => (↑(Real.sqrt (b.energy s)) : ℂ) ^ 2)
    (g := fun s => (b.energy s : ℂ)) ?_
  exact Eventually.of_forall fun s => by dsimp only; rw [← Complex.ofReal_pow, Real.sq_sqrt (b.energy_nonneg s)]

theorem distance_derivative (hε : 0 < ε) : D (b.distanceGerm hε ^ 2) = -2 * b.velocityGerm := by
  rw [b.distance_sq hε, D_realGerm]
  refine eq_of_eventually (f := fun s => (↑(deriv b.energy s) : ℂ))
    (g := fun s => -2 * (↑(-2 * b.g s * b.v s) : ℂ)) ?_
  filter_upwards [b.distance] with s hs
  rw [show deriv b.energy s = _ from hs.deriv]
  push_cast
  ring

private theorem leading_at_zero (hε : 0 < ε) (hπ : ε < π / 2) :
    4 * (cos ε : ℂ) * (↑(-b.q 0 * sin (b.v 0 / 2) * cos ((b.u 0 + 0) / 2)) : ℂ) ^ 2 -
      (1 - (cos ε : ℂ) ^ 2) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) ≠ 0 := by
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hc : 1 - cos ε ≠ 0 := by nlinarith [sin_sq_add_cos_sq ε]
  have hh : sin (ε / 2) ^ 2 = (1 - cos ε) / 2 := by
    rw [Real.sin_sq, Real.cos_sq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have h : 4 * cos ε * (-sin (ε / 2)) ^ 2 - (1 - cos ε ^ 2) ≠ 0 := by
    rw [neg_sq, hh, show 4 * cos ε * ((1 - cos ε) / 2) - (1 - cos ε ^ 2) =
      -(1 - cos ε) ^ 2 by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ hc)
  simp only [b.q_zero, b.v_zero, b.u_zero, zero_add, zero_div, cos_zero, mul_one, neg_one_mul,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  exact_mod_cast h

/-- Simultaneous realization of the four observables of equation (3.1). -/
def outputs (hε : 0 < ε) (hπ : ε < π / 2) : Outputs (b.phase hε hπ) where
  velocity := b.velocityGerm
  midpoint := b.midpointGerm
  distance := b.distanceGerm hε
  transport := b.transportGerm
  initial := by
    refine eq_of_eventually (f := fun s => (↑(-2 * b.g s * b.v s) : ℂ))
      (g := fun s => 2 * Complex.I * (Complex.I * (s : ℂ) - Complex.I * (b.u s : ℂ))) ?_
    filter_upwards [b.near] with s hs
    have he := congrArg Complex.ofReal hs.phase
    push_cast at he ⊢
    rw [he, ← mul_sub, ← mul_assoc, mul_assoc 2, Complex.I_mul_I]
    ring
  energy := b.distance_derivative hε
  finalEntry := by
    let e := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))
    refine eq_of_eventually (f := fun s => 2 * (↑(cos ε * cos (b.u s)) : ℂ))
      (g := fun s => (cos ε : ℂ) * (e (b.u s) + (e (b.u s))⁻¹)) ?_
    filter_upwards with s
    unfold e
    rw [phase_cos]
    push_cast
    ring
  midEq := by
    let m := fun s => (↑(-b.q s * sin (b.v s / 2) * cos ((b.u s + s) / 2)) : ℂ)
    let e := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))
    let c : ℂ := cos ε
    refine eq_of_eventually (f := fun s =>
      (4 * c * m s ^ 2 - (1 - c ^ 2) * e s) * e (b.u s) ^ 2 +
        (8 * m s ^ 2 - 2 * (1 - c ^ 2)) * e (b.u s) +
        (4 * c * m s ^ 2 - (1 - c ^ 2) * (e s)⁻¹)) (g := fun _ => 0) ?_
    exact b.near.mono fun _ hs => midpoint_equation hs
  leading := by
    let m := fun s => (↑(-b.q s * sin (b.v s / 2) * cos ((b.u s + s) / 2)) : ℂ)
    have hm : ContinuousAt m 0 := by
      have hq := b.aq.continuousAt
      have hv := b.av.continuousAt
      have hu := b.au.continuousAt
      unfold m
      fun_prop
    refine ne_zero_of_value (f := fun s => 4 * (cos ε : ℂ) * m s ^ 2 -
      (1 - (cos ε : ℂ) ^ 2) * Complex.exp (Complex.I * (s : ℂ))) ?_ (b.leading_at_zero hε hπ)
    fun_prop

end Branch
end Stiefel
