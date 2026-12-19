import Stiefel.AnalyticPhase
import Stiefel.GeoMatrix
import Stiefel.Extension
import Stiefel.ScalarODE

/-!
# From formulas in endpoint entries to formulas in the parameter

The input set includes every complex constant, so it also supplies the
entries of the fixed frame, the fixed transported vector and the midpoint
time. No inverse parametrization of the endpoint curve is required.
-/

noncomputable section

namespace Stiefel

open Active Mero Filter

/-- Obtainability from the specified input germs. Intermediate quantities may
live in any characteristic-zero differential field extending the germ field. -/
def InInputs (inputs : Set Mero) (y : Mero) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (d : Derivation ℤ F F) (i : Mero →+* F),
    (∀ a, d (i a) = i (Mero.D a)) ∧
    ∀ K : Subfield F, FormulaClosed d K → (∀ a ∈ inputs, i a ∈ K) → i y ∈ K

/-- All complex constants and all entries of the elementary endpoint curve. -/
def endpointInputs (m r : ℕ) (ε : ℝ) : Set Mero :=
  Set.range Mero.C ∪ Set.range (fun p : Rows m r × Cols m =>
    realGerm (fun s => frame m r (endpoint ε s) p.1 p.2) (endpoint_analytic ε p.1 p.2 0))

private theorem trig_mem {K : Subfield Mero} (h : FormulaClosed Mero.D K)
    (hs : realGerm id analyticAt_id ∈ K) :
    realGerm Real.cos Real.analyticAt_cos ∈ K ∧ realGerm Real.sin Real.analyticAt_sin ∈ K := by
  let z := unitGerm id analyticAt_id
  have hz : z ∈ K :=
    h.exponential (mul_mem (h.consts (D_C Complex.I)) hs) (D_unitGerm analyticAt_id)
  have hc : realGerm Real.cos Real.analyticAt_cos = (z + z⁻¹) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : Mero) ≠ 0)).mpr
    refine eq_of_eventually (f := fun s => (Real.cos s : ℂ) * 2)
      (g := fun s => Complex.exp (Complex.I * (s : ℂ)) + (Complex.exp (Complex.I * (s : ℂ)))⁻¹) ?_
    filter_upwards with s
    rw [phase_cos, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm]
  have hcK : realGerm Real.cos Real.analyticAt_cos ∈ K := by
    rw [hc]
    exact div_mem (add_mem hz (inv_mem hz)) (by simp)
  have hsin : realGerm Real.sin Real.analyticAt_sin = -D (realGerm Real.cos Real.analyticAt_cos) := by
    rw [D_realGerm]
    refine eq_of_eventually (f := fun s => (Real.sin s : ℂ))
      (g := fun s => -((deriv Real.cos s : ℝ) : ℂ)) ?_
    filter_upwards with s
    simp [Real.deriv_cos]
  exact ⟨hcK, hsin.symm ▸ neg_mem (h.stable _ hcK)⟩

/-- Substitution of the explicit endpoint curve preserves obtainability. -/
theorem inInputs_representable {m r : ℕ} {ε : ℝ} {y : Mero}
    (h : InInputs (endpointInputs m r ε) y) :
    Representable Mero.D (Mero.realGerm id analyticAt_id) y := by
  obtain ⟨F, _, _, d, i, hi, h⟩ := h
  refine ⟨F, inferInstance, inferInstance, d, i, hi, ?_⟩
  intro K hK hs
  have hc := hK.comap i hi
  have hcst (a : ℂ) : C a ∈ K.comap i := hc.consts (D_C a)
  apply h K hK
  rintro _ (⟨a, rfl⟩ | ⟨⟨j, k⟩, rfl⟩)
  · exact hcst a
  obtain ⟨a, b, c, he⟩ := endpoint_elementary ε j k
  obtain ⟨hcos, hsin⟩ := trig_mem hc hs
  have heq : realGerm (fun s => frame m r (endpoint ε s) j k) (endpoint_analytic ε j k 0) =
      C a + C b * realGerm Real.cos Real.analyticAt_cos +
      C c * realGerm Real.sin Real.analyticAt_sin := by
    refine eq_of_eventually (f := fun s => ↑(frame m r (endpoint ε s) j k))
      (g := fun s => (a : ℂ) + (b : ℂ) * (Real.cos s : ℂ) + (c : ℂ) * (Real.sin s : ℂ)) ?_
    filter_upwards with s
    rw [he]
    push_cast
    rfl
  change realGerm _ (endpoint_analytic ε j k 0) ∈ K.comap i
  rw [heq]
  exact add_mem (add_mem (hcst a) (mul_mem (hcst b) hcos)) (mul_mem (hcst c) hsin)

end Stiefel
