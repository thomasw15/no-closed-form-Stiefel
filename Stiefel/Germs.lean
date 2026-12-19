import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Derivation.Basic

/-!
# Meromorphic germs as a differential field

Take complex-valued functions of one real variable, identifying functions that
agree on some punctured neighborhood of zero. Meromorphic representatives are
closed under the field operations and differentiation. The isolated-zero
principle guarantees that the inverse of a nonzero germ is its pointwise inverse.
-/

noncomputable section
open Filter
open scoped Topology

namespace Stiefel

private abbrev Ambient := Germ (𝓝[≠] (0 : ℝ)) ℂ

private def meroRing : Subring Ambient where
  carrier := {a | ∃ f : ℝ → ℂ, MeromorphicAt f 0 ∧ (f : Ambient) = a}
  zero_mem' := ⟨_, .const 0 0, rfl⟩
  one_mem' := ⟨_, .const 1 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, hf.neg, rfl⟩

/-- Complex-valued meromorphic germs of one real variable at zero. -/
def Mero := ↥meroRing
  deriving CommRing

namespace Mero

/-- The germ represented by a meromorphic function. -/
def ofMeromorphic (f : ℝ → ℂ) (hf : MeromorphicAt f 0) : Mero :=
  ⟨(f : Ambient), f, hf, rfl⟩

/-- The germ represented by an analytic function. -/
def ofAnalytic (f : ℝ → ℂ) (hf : AnalyticAt ℝ f 0) : Mero :=
  ofMeromorphic f hf.meromorphicAt

variable {f g : ℝ → ℂ}

theorem ofMeromorphic_eq_iff {hf : MeromorphicAt f 0} {hg : MeromorphicAt g 0} :
    ofMeromorphic f hf = ofMeromorphic g hg ↔ f =ᶠ[𝓝[≠] (0 : ℝ)] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem ofAnalytic_eq_iff {hf : AnalyticAt ℝ f 0} {hg : AnalyticAt ℝ g 0} :
    ofAnalytic f hf = ofAnalytic g hg ↔ f =ᶠ[𝓝 (0 : ℝ)] g := by
  refine ofMeromorphic_eq_iff.trans ⟨fun h => ?_, fun h => h.filter_mono nhdsWithin_le_nhds⟩
  exact (hf.frequently_eq_iff_eventually_eq hg).mp h.frequently

theorem induction_on {p : Mero → Prop} (a : Mero)
    (h : ∀ (f : ℝ → ℂ) (hf : MeromorphicAt f 0), p (ofMeromorphic f hf)) : p a := by
  obtain ⟨a, f, hf, rfl⟩ := a
  exact h f hf

private def pointInv (a : Mero) : Mero :=
  ⟨(a : ↥meroRing).val⁻¹, by
    obtain ⟨f, hf, he⟩ := (a : ↥meroRing).property
    rw [← he]
    exact ⟨_, hf.inv, rfl⟩⟩

private theorem distinct : (0 : Mero) ≠ 1 := by
  intro he
  have h : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => 1) :=
    (ofMeromorphic_eq_iff (hf := .const _ _) (hg := .const _ _)).mp he
  obtain ⟨_, h₀⟩ := h.exists
  exact zero_ne_one h₀

instance : Field Mero where
  __ := (inferInstance : CommRing Mero)
  inv := pointInv
  inv_zero := by
    change ofMeromorphic _ (MeromorphicAt.const (0 : ℂ) (0 : ℝ)).inv =
      ofMeromorphic _ (MeromorphicAt.const 0 0)
    exact ofMeromorphic_eq_iff.mpr (Eventually.of_forall fun _ => inv_zero)
  mul_inv_cancel a := by
    induction a using induction_on with
    | h f hf =>
      intro ha
      change ofMeromorphic _ (hf.mul hf.inv) = ofMeromorphic _ (MeromorphicAt.const 1 0)
      apply ofMeromorphic_eq_iff.mpr
      rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz | hn
      · exact (ha ((ofMeromorphic_eq_iff (hg := .const 0 0)).mpr hz)).elim
      exact hn.mono fun _ h => mul_inv_cancel₀ h
  exists_pair_ne := ⟨_, _, distinct⟩
  nnqsmul := _
  qsmul := _

/-- The embedding of complex constants as germs. -/
def C : ℂ →+* Mero where
  toFun z := ofMeromorphic _ (.const z 0)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : CharZero Mero := charZero_of_injective_ringHom C.injective

private def ambientDeriv : Ambient → Ambient :=
  Germ.map' (fun f : ℝ → ℂ => deriv f) fun _ _ h => h.nhdsNE_deriv

private def diff (a : Mero) : Mero :=
  ⟨ambientDeriv (a : ↥meroRing).val, by
    obtain ⟨f, hf, he⟩ := (a : ↥meroRing).property
    rw [← he]
    exact ⟨_, hf.deriv, rfl⟩⟩

private theorem diff_const (z : ℂ) : diff (C z) = 0 := by
  change ofMeromorphic _ (MeromorphicAt.const z (0 : ℝ)).deriv =
    ofMeromorphic _ (MeromorphicAt.const 0 0)
  apply ofMeromorphic_eq_iff.mpr
  exact Eventually.of_forall fun x => deriv_const x z

private def diffAdd : Mero →+ Mero where
  toFun := diff
  map_zero' := diff_const 0
  map_add' a b := by
    induction a using induction_on with
    | h f hf =>
      induction b using induction_on with
      | h g hg =>
        change ofMeromorphic _ (hf.add hg).deriv = ofMeromorphic _ (hf.deriv.add hg.deriv)
        apply ofMeromorphic_eq_iff.mpr
        filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hx hy
        exact deriv_add hx.differentiableAt hy.differentiableAt

/-- Differentiation with respect to the real variable, acting on germs. -/
def D : Derivation ℤ Mero Mero where
  toLinearMap := diffAdd.toIntLinearMap
  map_one_eq_zero' := diff_const 1
  leibniz' a b := by
    induction a using induction_on with
    | h f hf =>
      induction b using induction_on with
      | h g hg =>
        change ofMeromorphic _ (hf.mul hg).deriv =
          ofMeromorphic _ ((hf.mul hg.deriv).add (hg.mul hf.deriv))
        apply ofMeromorphic_eq_iff.mpr
        filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hx hy
        rw [deriv_mul hx.differentiableAt hy.differentiableAt]
        simp only [Pi.add_apply, Pi.mul_apply, add_comm, mul_comm]

@[simp] theorem D_C (z : ℂ) : D (C z) = 0 := diff_const z

theorem D_ofMeromorphic (hf : MeromorphicAt f 0) :
    D (ofMeromorphic f hf) = ofMeromorphic (deriv f) hf.deriv := rfl

theorem D_ofAnalytic (hf : AnalyticAt ℝ f 0) :
    D (ofAnalytic f hf) = ofAnalytic (deriv f) hf.deriv := rfl

@[simp] theorem ofAnalytic_const (z : ℂ) :
    ofAnalytic (fun _ => z) analyticAt_const = C z := rfl

theorem ofAnalytic_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    ofAnalytic (f + g) (hf.add hg) = ofAnalytic f hf + ofAnalytic g hg := rfl

theorem ofAnalytic_neg (hf : AnalyticAt ℝ f 0) :
    ofAnalytic (-f) hf.neg = -ofAnalytic f hf := rfl

theorem ofAnalytic_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    ofAnalytic (f - g) (hf.sub hg) = ofAnalytic f hf - ofAnalytic g hg := rfl

theorem ofAnalytic_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    ofAnalytic (f * g) (hf.mul hg) = ofAnalytic f hf * ofAnalytic g hg := rfl

theorem ofAnalytic_pow (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    ofAnalytic (f ^ n) (hf.pow n) = ofAnalytic f hf ^ n := rfl

/-- Forget meromorphy to compare representatives in the ordinary ring of germs. -/
def val (a : Mero) : Germ (𝓝[≠] (0 : ℝ)) ℂ := Subtype.val (a : ↥meroRing)

theorem eq_of_eventually {a b : Mero} (h : f =ᶠ[𝓝 (0 : ℝ)] g)
    (ha : a.val = f := by rfl) (hb : b.val = g := by rfl) : a = b :=
  Subtype.ext (ha.trans ((h.filter_mono nhdsWithin_le_nhds).germ_eq.trans hb.symm))

theorem ne_zero_of_value {a : Mero} (hf : ContinuousAt f 0) (hn : f 0 ≠ 0)
    (ha : a.val = f := by rfl) : a ≠ 0 := by
  intro h
  have he : (f : Ambient) = ((fun _ : ℝ => (0 : ℂ)) : Ambient) := ha.symm.trans (congrArg val h)
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 :=
    (hf.eventually_ne hn).filter_mono nhdsWithin_le_nhds
  obtain ⟨_, h₁, h₂⟩ := (hne.and (Germ.coe_eq.mp he)).exists
  exact h₁ h₂

theorem ofAnalytic_ne_zero {hf : AnalyticAt ℝ f 0} (hn : f 0 ≠ 0) :
    ofAnalytic f hf ≠ 0 :=
  ne_zero_of_value hf.continuousAt hn

end Mero
end Stiefel
