import Stiefel.Obstruction
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Restricting complex meromorphic solutions to the real parameter

A complex germ at zero can be used as a germ in the real parameter of the
endpoint arc. Restriction preserves the differential field operations and
reflects equality by isolated zeros. All identities use punctured neighborhoods,
so a pole at the center is allowed and the value assigned there is immaterial.
-/

noncomputable section
namespace Stiefel.Painleve

open Filter
open scoped Topology

variable {f g : ℂ → ℂ}

private theorem restrict_meromorphic (hf : MeromorphicAt f 0) :
    MeromorphicAt (f ∘ Complex.ofReal) (0 : ℝ) := by
  have h : MeromorphicAt f ((0 : ℝ) : ℂ) := by simpa using hf
  exact h.comp_analyticAt (Complex.ofRealCLM.analyticAt _)

private theorem restrict_punctured :
    Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx

/-- Restriction of a complex meromorphic germ to the real axis. -/
def restrictGerm (f : ℂ → ℂ) (hf : MeromorphicAt f 0) : Mero :=
  Mero.ofMeromorphic (f ∘ Complex.ofReal) (restrict_meromorphic hf)

/-- Restriction is faithful on complex meromorphic germs. -/
theorem restrictGerm_eq_iff {hf : MeromorphicAt f 0} {hg : MeromorphicAt g 0} :
    restrictGerm f hf = restrictGerm g hg ↔ f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  rw [restrictGerm, restrictGerm, Mero.ofMeromorphic_eq_iff]
  constructor
  · intro h
    rcases (hf.sub hg).eventually_eq_zero_or_eventually_ne_zero with he | hn
    · exact he.mono fun _ hz => sub_eq_zero.mp hz
    · obtain ⟨x, hne, heq⟩ := ((restrict_punctured.eventually hn).and h).exists
      exact False.elim (hne (sub_eq_zero.mpr heq))
  · exact fun h => h.comp_tendsto restrict_punctured

theorem restrictGerm_ne_zero_iff {hf : MeromorphicAt f 0} :
    restrictGerm f hf ≠ 0 ↔ ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
  change restrictGerm f hf ≠ restrictGerm _ (.const 0 0) ↔ _
  rw [ne_eq, restrictGerm_eq_iff]
  constructor
  · exact fun h => hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left h
  · intro hn he
    obtain ⟨z, hne, heq⟩ := (hn.and he).exists
    exact hne heq

/-- Complex differentiation and differentiation along the real axis agree
on the punctured neighborhood where the representative is holomorphic. -/
theorem D_restrictGerm (hf : MeromorphicAt f 0) :
    Mero.D (restrictGerm f hf) = restrictGerm (deriv f) hf.deriv := by
  rw [restrictGerm, restrictGerm, Mero.D_ofMeromorphic]
  apply Mero.ofMeromorphic_eq_iff.mpr
  filter_upwards [restrict_punctured.eventually hf.eventually_analyticAt] with x hx
  exact hx.differentiableAt.hasDerivAt.comp_ofReal.deriv

/-- Transfer a second-order equation whose right hand side is represented
by `g`. This applies to each of the standard rational Painlevé expressions. -/
theorem restrictGerm_ode_iff {hf : MeromorphicAt f 0} {hg : MeromorphicAt g 0} :
    Mero.D (Mero.D (restrictGerm f hf)) = restrictGerm g hg ↔
      deriv (deriv f) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  rw [D_restrictGerm, D_restrictGerm, restrictGerm_eq_iff]

@[simp] theorem restrictGerm_id : restrictGerm id (.id 0) = parameterGerm := rfl

@[simp] theorem restrictGerm_const (z : ℂ) :
    restrictGerm (fun _ => z) (.const z 0) = Mero.C z := rfl

theorem restrictGerm_add (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0) :
    restrictGerm (f + g) (hf.add hg) = restrictGerm f hf + restrictGerm g hg := rfl

theorem restrictGerm_sub (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0) :
    restrictGerm (f - g) (hf.sub hg) = restrictGerm f hf - restrictGerm g hg := rfl

theorem restrictGerm_neg (hf : MeromorphicAt f 0) :
    restrictGerm (-f) hf.neg = -restrictGerm f hf := rfl

theorem restrictGerm_mul (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0) :
    restrictGerm (f * g) (hf.mul hg) = restrictGerm f hf * restrictGerm g hg := rfl

theorem restrictGerm_pow (hf : MeromorphicAt f 0) (n : ℕ) :
    restrictGerm (f ^ n) (hf.pow n) = restrictGerm f hf ^ n := rfl

theorem restrictGerm_inv (hf : MeromorphicAt f 0) :
    restrictGerm f⁻¹ hf.inv = (restrictGerm f hf)⁻¹ := rfl

theorem restrictGerm_div (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0) :
    restrictGerm (f / g) (hf.div hg) = restrictGerm f hf / restrictGerm g hg := rfl

end Stiefel.Painleve
