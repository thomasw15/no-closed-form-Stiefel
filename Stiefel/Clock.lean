import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Reparametrizing a curve with possibly vanishing speed

For any strict upper bound `M` on length, add a small positive constant
to the speed so its integral is exactly `M`. The inverse of the normalized
cumulative integral gives a new parametrization whose speed is at most `M`.
The positive offset permits stationary points in the original curve.
-/

noncomputable section
namespace Stiefel.Active

open Set Filter Function
open scoped Topology

/-- Inverse normalized arclength, with a positive regularization of the speed.
Continuity of the speed is needed only on the original closed interval. -/
theorem normalized_clock {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t)
    {M : ℝ} (hM : (∫ t in (0 : ℝ)..1, v t) < M) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ σ 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivAt σ d t ∧ 0 < d ∧ d * v (σ t) ≤ M := by
  let V := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) ((Icc 0 1).restrict v)
  have hc : Continuous V := hv.restrict.comp continuous_projIcc
  have hvv : EqOn V v (Icc 0 1) := by
    intro t ht
    unfold V
    rw [IccExtend_of_mem _ _ ht]
    rfl
  have hp (t : ℝ) : 0 ≤ V t := hn _ (projIcc 0 1 zero_le_one t).property
  let L := ∫ t in (0 : ℝ)..1, v t
  have hl : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one hn
  have hm : 0 < M := hl.trans_lt hM
  let ε := M - L
  have hε : 0 < ε := sub_pos.mpr hM
  let τ := fun t : ℝ => ((∫ r in (0 : ℝ)..t, V r) + t * ε) / M
  have h0 : τ 0 = 0 := by simp [τ]
  have h1 : τ 1 = 1 := by
    have h : (∫ r in (0 : ℝ)..1, V r) = L :=
      intervalIntegral.integral_congr (by rwa [uIcc_of_le zero_le_one])
    simp only [τ, h, one_mul, ε, add_sub_cancel, div_self hm.ne']
  have hτ (t : ℝ) : HasStrictDerivAt τ ((V t + ε) / M) t := by
    simpa only [one_mul] using!
      ((hc.integral_hasStrictDerivAt 0 t).add ((hasStrictDerivAt_id t).mul_const ε)).div_const M
  have hpos (t : ℝ) : 0 < (V t + ε) / M := div_pos (add_pos_of_nonneg_of_pos (hp t) hε) hm
  have hmono : StrictMono τ :=
    strictMono_of_hasDerivAt_pos (fun t => (hτ t).hasDerivAt) hpos
  have hct : Continuous τ := continuous_iff_continuousAt.mpr fun t => (hτ t).hasDerivAt.continuousAt
  let σ := invFun τ
  have hs : LeftInverse σ τ := leftInverse_invFun hmono.injective
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ u ∈ Icc (0 : ℝ) 1, τ u = t :=
    intermediate_value_Icc zero_le_one hct.continuousOn (by rwa [h0, h1])
  refine ⟨σ, by simpa only [h0] using hs 0, by simpa only [h1] using hs 1, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := hr t ht
    rwa [hs u]
  intro t ht
  obtain ⟨u, hu, rfl⟩ := hr t ht
  have he := (hτ u).to_local_left_inverse (hpos u).ne' (g := σ) (Eventually.of_forall hs)
  refine ⟨_, he.hasDerivAt, inv_pos.mpr (hpos u), ?_⟩
  rw [hs u, ← hvv hu, inv_mul_le_iff₀ (hpos u), div_mul_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right hε.le

end Stiefel.Active
