import Stiefel.Extension
import Stiefel.ScalarODE
import Stiefel.AnalyticPhase

/-!
# The four non-representability results

The algebraic argument uses the specific coefficients of the two quadratics.
All branch choices and nonvanishing conditions are discharged for the actual
germs in the final two theorems.
-/

noncomputable section
namespace Stiefel
variable {E : Type} [Field E] [CharZero E] {D : Derivation ℤ E E}
  {p : Phase D} {K : Subfield E}

omit [CharZero E] in
private theorem num_mem (K : Subfield E) (n : ℕ) : (n : E) ∈ K := by
  simp

namespace Outputs

variable (o : Outputs p)

private theorem recover_velocity (h : FormulaClosed D K) (hv : o.velocity ∈ K) : p.x ∈ K := by
  have hi : p.i ∈ K := h.consts p.di
  have hr : p.r ∈ K := h.primitive (by rw [p.dr]; exact hi)
  have ha : p.a ∈ K := by
    have hn : 2 * p.i ≠ 0 := mul_ne_zero (by norm_num) p.i_ne
    have e : p.a = p.r - o.velocity / (2 * p.i) := by
      rw [o.initial, mul_div_cancel_left₀ _ hn, sub_sub_cancel]
    rw [e]
    exact sub_mem hr (div_mem hv (mul_mem (num_mem K 2) hi))
  apply h.exponential ha
  rw [p.logx, mul_div_cancel₀ _ p.x_ne]

private theorem recover_distance (h : FormulaClosed D K) (hd : o.distance ∈ K) : p.x ∈ K := by
  apply o.recover_velocity h
  have e := h.stable _ (pow_mem hd 2)
  rw [o.energy] at e
  have hv := div_mem e (neg_mem (num_mem K 2))
  norm_num at hv
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (-2 : E) ≠ 0)] using hv

omit [CharZero E] in
private theorem recover_transport (h : FormulaClosed D K) (ht : o.transport ∈ K) : p.x ∈ K := by
  apply h.algebraic
  apply reciprocal_root p.x_ne
  have he : p.x + p.x⁻¹ = 2 * o.transport / p.c := by
    rw [o.finalEntry, mul_div_cancel_left₀ _ p.c_ne]
  rw [he]
  exact div_mem (mul_mem (num_mem K 2) ht) (h.consts p.dc)

omit [CharZero E] in
private theorem recover_midpoint (hz : D p.z = p.z * D p.r)
    (h : FormulaClosed D K) (hm : o.midpoint ∈ K) : p.x ∈ K := by
  have hc : p.c ∈ K := h.consts p.dc
  have hr : p.r ∈ K := h.primitive (by rw [p.dr]; exact h.consts p.di)
  have hZ := h.exponential hr hz
  have hs := sub_mem (one_mem K) (pow_mem hc 2)
  have ht := mul_mem (mul_mem (num_mem K 4) hc) (pow_mem hm 2)
  exact h.algebraic _ (quadratic_root (sub_mem ht (mul_mem hs hZ))
    (sub_mem (mul_mem (num_mem K 8) (pow_mem hm 2)) (mul_mem (num_mem K 2) hs))
    (sub_mem ht (mul_mem hs (inv_mem hZ))) o.leading o.midEq)

theorem exclusions {s : E} (hs : D s = 1) (hz : D p.z = p.z * D p.r) :
    ¬ Representable D s o.velocity ∧ ¬ Representable D s o.midpoint ∧
    ¬ Representable D s o.distance ∧ ¬ Representable D s o.transport := by
  have ht : ∀ L : Subfield E, FormulaClosed D L → s ∈ L :=
    fun L h => h.primitive (by rw [hs]; exact one_mem L)
  exact ⟨p.exclude ht (fun _ => o.recover_velocity), p.exclude ht (fun _ => o.recover_midpoint hz),
    p.exclude ht (fun _ => o.recover_distance), p.exclude ht (fun _ => o.recover_transport)⟩

end Outputs

open Mero

/-- The independent variable, as a meromorphic germ at the origin. -/
def parameterGerm : Mero := realGerm id analyticAt_id

theorem parameter_deriv : Mero.D parameterGerm = 1 := by
  rw [parameterGerm, D_realGerm]
  refine eq_of_eventually (f := fun s => ((deriv (id : ℝ → ℝ) s : ℝ) : ℂ))
    (g := fun _ => 1) ?_
  exact Filter.Eventually.of_forall fun s => by simp

namespace Branch
variable {ε : ℝ} (b : Branch ε)

/-- The non-representability conclusion of Lemma 3.2. -/
theorem inverse_excluded (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    ¬ Representable Mero.D parameterGerm (unitGerm b.u b.au) :=
  (b.phase hε hπ).exclude (fun K h => h.primitive (by rw [parameter_deriv]; exact one_mem K))
    (fun _ _ h => h)

/-- The four germs of (3.1) are simultaneously excluded, for every acute ε. -/
theorem four_exclusions (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    ¬ Representable Mero.D parameterGerm b.velocityGerm ∧
    ¬ Representable Mero.D parameterGerm b.midpointGerm ∧
    ¬ Representable Mero.D parameterGerm (b.distanceGerm hε) ∧
    ¬ Representable Mero.D parameterGerm b.transportGerm :=
  (b.outputs hε hπ).exclusions parameter_deriv (D_unitGerm analyticAt_id)

end Branch
end Stiefel
