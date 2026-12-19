import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The real angle parametrization of the inverse in Lemma 3.2

Write `x = exp(i u)` and `f = exp(i v)`. In these coordinates the implicit
equation becomes `s = u + g v`. This file constructs the branch by the
analytic inverse function theorem and differentiates its energy.
-/

open Filter Real
open scoped Topology

noncomputable section
namespace Stiefel

/-- Pointwise equations of the phase variables on a neighborhood of the origin. -/
structure BranchAt (ε s u v g q : ℝ) : Prop where
  phase : s = u + g * v
  cosv : cos v = cos ε * cos u
  gsin : g * sin v = cos ε * sin u
  qsin : q * sin v = sin ε
  unit : g ^ 2 + q ^ 2 = 1
  sin_ne : sin v ≠ 0
  q_ne : q ≠ 0
  half_ne : cos (v / 2) ≠ 0

/-- An analytic branch through the initial angles `(0, ε)`. -/
structure Branch (ε : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  g : ℝ → ℝ
  q : ℝ → ℝ
  u_zero : u 0 = 0
  v_zero : v 0 = ε
  g_zero : g 0 = 0
  q_zero : q 0 = 1
  au : AnalyticAt ℝ u 0
  av : AnalyticAt ℝ v 0
  ag : AnalyticAt ℝ g 0
  aq : AnalyticAt ℝ q 0
  near : ∀ᶠ s in 𝓝 (0 : ℝ), BranchAt ε s (u s) (v s) (g s) (q s)

/-- Differentiating `cos v = cos ε cos u` gives `v' = g u'`. -/
theorem Branch.v_deriv {ε : ℝ} (b : Branch ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt b.v (b.g s * deriv b.u s) s := by
  filter_upwards [b.near.eventually_nhds, b.au.eventually_analyticAt,
    b.av.eventually_analyticAt] with s hs hu hv
  have h := hs.self_of_nhds
  have du := hu.differentiableAt.hasDerivAt
  have dv := hv.differentiableAt.hasDerivAt
  have deq := dv.cos.unique ((du.cos.const_mul (cos ε)).congr_of_eventuallyEq
    (show (fun t => cos (b.v t)) =ᶠ[𝓝 s] (fun t => cos ε * cos (b.u t)) from
      hs.mono fun _ ht => ht.cosv))
  have hd : deriv b.v s = b.g s * deriv b.u s := by
    apply mul_left_cancel₀ h.sin_ne
    calc
      _ = cos ε * sin (b.u s) * deriv b.u s := by linarith
      _ = _ := by rw [← h.gsin]; ring
  exact hd ▸ dv

/-- Differentiate the squared speed directly, using `g v = s - u`. -/
theorem Branch.distance {ε : ℝ} (b : Branch ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun r => 2 * (b.v r ^ 2 + (b.g r * b.v r) ^ 2)) (4 * b.g s * b.v s) s := by
  filter_upwards [b.near.eventually_nhds, b.au.eventually_analyticAt,
    b.v_deriv] with s hs hu dv
  have d : HasDerivAt (fun t => b.g t * b.v t) (1 - deriv b.u s) s := by
    refine ((hasDerivAt_id' s).sub hu.differentiableAt.hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [hs] with t ht
    change b.g t * b.v t = t - b.u t
    linarith [ht.phase]
  convert! ((dv.pow 2).add (d.pow 2)).const_mul 2 using 1
  ring

private theorem arccos_analytic {ε : ℝ} (hε : 0 < ε) (hπ : ε < π) :
    AnalyticAt ℝ arccos (cos ε) := by
  have hn : deriv cos ε ≠ 0 := by
    rw [Real.deriv_cos]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi hε hπ).ne'
  apply (analyticAt_comp_iff_of_deriv_ne_zero Real.analyticAt_cos hn).mp
  apply (analyticAt_id : AnalyticAt ℝ (id : ℝ → ℝ) ε).congr
  filter_upwards [lt_mem_nhds hε, gt_mem_nhds hπ] with t ht ht'
  exact (arccos_cos ht.le ht'.le).symm

private theorem unit_eq {ε u v g q : ℝ} (hv : cos v = cos ε * cos u)
    (hs : sin v ≠ 0) (hg : g * sin v = cos ε * sin u) (hq : q * sin v = sin ε) :
    g ^ 2 + q ^ 2 = 1 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hs)
  rw [add_mul, ← mul_pow, ← mul_pow, hg, hq, one_mul]
  have h := sin_sq_add_cos_sq v
  rw [hv] at h
  linear_combination cos ε ^ 2 * sin_sq_add_cos_sq u + sin_sq_add_cos_sq ε - h

/-- The inverse branch is real analytic for every acute choice of ε.
The forward change of variables has derivative `1 + ε cos ε / sin ε` at zero. -/
theorem branch_exists {ε : ℝ} (hε : 0 < ε) (hπ : ε < π / 2) : Nonempty (Branch ε) := by
  have hπ' : ε < π := by linarith
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε hπ'
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  let V := fun t : ℝ => arccos (cos ε * cos t)
  let G := fun t : ℝ => (cos ε * sin t) / sin (V t)
  let Q := fun t : ℝ => sin ε / sin (V t)
  let F := fun t : ℝ => t + G t * V t
  have v0 : V 0 = ε := by simp [V, arccos_cos hε.le hπ'.le]
  have g0 : G 0 = 0 := by simp [G]
  have q0 : Q 0 = 1 := by simp [Q, v0, hs.ne']
  have f0 : F 0 = 0 := by simp [F, g0]
  have hV : AnalyticAt ℝ V 0 := by
    have h : AnalyticAt ℝ (fun t : ℝ => cos ε * cos t) 0 :=
      analyticAt_const.mul Real.analyticAt_cos
    have ha : AnalyticAt ℝ arccos (cos ε * cos 0) := by
      simpa using arccos_analytic hε hπ'
    exact ha.comp (f := fun t : ℝ => cos ε * cos t) h
  have hn : sin (V 0) ≠ 0 := by rw [v0]; exact hs.ne'
  have hG : AnalyticAt ℝ G 0 :=
    (analyticAt_const.mul Real.analyticAt_sin).div (Real.analyticAt_sin.comp hV) hn
  have hQ : AnalyticAt ℝ Q 0 :=
    analyticAt_const.div (Real.analyticAt_sin.comp hV) hn
  have hF : AnalyticAt ℝ F 0 := analyticAt_id.add (hG.mul hV)
  have dV := hV.differentiableAt.hasDerivAt
  have dG : HasDerivAt G (cos ε / sin ε) 0 := by
    convert! ((Real.hasDerivAt_sin 0).const_mul (cos ε)).fun_div dV.sin hn using 1
    simp only [v0, cos_zero, sin_zero, mul_one, mul_zero, zero_mul, sub_zero]
    field_simp
  have dF : HasDerivAt F (1 + cos ε / sin ε * ε) 0 := by
    convert! (hasDerivAt_id' (0 : ℝ)).add (dG.mul dV) using 1
    simp [g0, v0]
  have dF_ne : deriv F 0 ≠ 0 := by
    rw [dF.deriv]
    exact (add_pos zero_lt_one (mul_pos (div_pos hc hs) hε)).ne'
  let u := hF.hasStrictDerivAt.localInverse F (deriv F 0) 0 dF_ne
  have au : AnalyticAt ℝ u 0 := f0 ▸ hF.analyticAt_localInverse dF_ne
  have u0 : u 0 = 0 := by
    have h : u (F 0) = 0 :=
      (hF.hasStrictDerivAt.eventually_left_inverse dF_ne).self_of_nhds
    rwa [f0] at h
  have inv : ∀ᶠ s in 𝓝 (0 : ℝ), F (u s) = s := by
    have h : ∀ᶠ s in 𝓝 (F 0), F (u s) = s :=
      hF.hasStrictDerivAt.eventually_right_inverse dF_ne
    rwa [f0] at h
  have av : AnalyticAt ℝ (V ∘ u) 0 := (show AnalyticAt ℝ V (u 0) by rwa [u0]).comp au
  have ag : AnalyticAt ℝ (G ∘ u) 0 := (show AnalyticAt ℝ G (u 0) by rwa [u0]).comp au
  have aq : AnalyticAt ℝ (Q ∘ u) 0 := (show AnalyticAt ℝ Q (u 0) by rwa [u0]).comp au
  refine ⟨⟨u, V ∘ u, G ∘ u, Q ∘ u, u0, by simp [u0, v0], by simp [u0, g0],
    by simp [u0, q0], au, av, ag, aq, ?_⟩⟩
  have vrange : ∀ᶠ s in 𝓝 (0 : ℝ), V (u s) ∈ Set.Ioo 0 π :=
    av.continuousAt.eventually (Ioo_mem_nhds (by simp [u0, v0, hε]) (by simp [u0, v0, hπ']))
  filter_upwards [inv, vrange] with s hI hr
  have ns := (sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
  have half : cos (V (u s) / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hr.1], by linarith [hr.2]⟩).ne'
  have hv : cos (V (u s)) = cos ε * cos (u s) := by
    apply cos_arccos
    · nlinarith [neg_one_le_cos (u s), cos_le_one ε]
    · nlinarith [cos_le_one (u s), cos_le_one ε]
  have hg : G (u s) * sin (V (u s)) = cos ε * sin (u s) := div_mul_cancel₀ _ ns
  have hq : Q (u s) * sin (V (u s)) = sin ε := div_mul_cancel₀ _ ns
  exact ⟨hI.symm, hv, hg, hq, unit_eq hv ns hg hq, ns, div_ne_zero hs.ne' ns, half⟩

end Stiefel
