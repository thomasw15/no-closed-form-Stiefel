import Stiefel.Main
import Stiefel.Tower

/-!
# No uniform formula on a neighborhood of the diagonal

The general claim only needs substitution on elementary trigonometric arcs.
The condition on a candidate below is imposed solely where the problem has
a unique solution and the scalar output is analytic. A different expression
and differential extension may be used on every arc.
-/

noncomputable section

namespace Stiefel
open Active Filter Matrix
open scoped Topology

variable {m r : ℕ}

/-- The scalar tests in equation (3.1). A formula for an entire output
would in particular give its indicated entry at the indicated time. -/
inductive Quantity
  | logarithm
  | midpoint
  | distance
  | transport
  deriving DecidableEq

def Quantity.read (q : Quantity) (X Y : Mat m r) (γ V W : ℝ → Mat m r) : ℝ :=
  match q with
  | .logarithm => V 0 row2 col1
  | .midpoint => γ (1 / 2) row3 col1
  | .distance => geodesicDistance X Y
  | .transport => W 1 row3 col1

/-- The inputs of a formula along a curve with fixed X, H and time. -/
def arcInputs (Y : ℝ → Mat m r)
    (h : ∀ i j, AnalyticAt ℝ (fun s => Y s i j) 0) : Set Mero :=
  Set.range Mero.C ∪ Set.range (fun p : Rows m r × Cols m =>
    Mero.realGerm (fun s => Y s p.1 p.2) (h p.1 p.2))

/-- A necessary substitution property for a uniform formula. We only test
real-analytic output germs on arcs with coordinates a + b cos(s) + c sin(s).
Constants include the fixed initial frame, tangent vector and evaluation time. -/
def SpecializesWith (canForm : Set Mero → Mero → Prop) (ρ : ℝ) (φ : Mat m r → Mat m r → Mat m r → ℝ) : Prop :=
  ∀ (X H : Mat m r) (Y : ℝ → Mat m r), Xᵀ * X = 1 → Xᵀ * H + Hᵀ * X = 0 →
    (∀ s, (Y s)ᵀ * Y s = 1) →
    (∀ i j, ∃ a b c : ℝ, ∀ s, Y s i j = a + b * Real.cos s + c * Real.sin s) →
    (∀ᶠ s in 𝓝 (0 : ℝ), geodesicDistance X (Y s) < ρ ∧ ∃ γ V W, Solves X (Y s) H γ V W) →
    ∀ (hY : ∀ i j, AnalyticAt ℝ (fun s => Y s i j) 0)
      (hf : AnalyticAt ℝ (fun s => φ X (Y s) H) 0),
      canForm (arcInputs Y hY) (Mero.realGerm (fun s => φ X (Y s) H) hf)

/-- Specialization in the differential-field closure formulation. -/
abbrev Specializes := @SpecializesWith m r InInputs

/-- A finite tower, with arbitrary intermediate differential extensions. -/
def FiniteFormula (inputs : Set Mero) (y : Mero) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (d : Derivation ℤ F F) (i : Mero →+* F),
    (∀ a, d (i a) = i (Mero.D a)) ∧
    ∃ (n : ℕ) (L : Subfield F), FormulaTower d (i '' inputs) n L ∧ i y ∈ L

theorem FiniteFormula.inInputs {S : Set Mero} {y : Mero} (h : FiniteFormula S y) :
    InInputs S y := by
  obtain ⟨_, _, _, _, i, hi, _, _, ht, hy⟩ := h
  exact ht.inInputs i hi hy

/-- Correctness is required only at well-posed inputs below the given radius. -/
def Computes (q : Quantity) (ρ : ℝ) (φ : Mat m r → Mat m r → Mat m r → ℝ) : Prop :=
  ∀ X Y H : Mat m r, Xᵀ * X = 1 → Yᵀ * Y = 1 → Xᵀ * H + Hᵀ * X = 0 →
    geodesicDistance X Y < ρ → ∀ γ V W, Solves X Y H γ V W → φ X Y H = q.read X Y γ V W

theorem Witness.excludes {ε ρ : ℝ} {γ V W : ℝ → ℝ → Mat m r}
    (h : Witness m r ε ρ γ V W) (q : Quantity) :
    NoFormula (endpointInputs m r ε)
      (fun s => q.read (baseFrame m r) (endFrame m r ε s) (γ s) (V s) (W s)) := by
  cases q
  · exact h.logarithm
  · exact h.midpoint
  · exact h.distance
  · exact h.transport

/-- No scalar candidate for any one of the four quantities can be both
correct and obtainable after elementary specialization, even locally. -/
theorem no_uniform_formula (m r : ℕ) (q : Quantity) (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ ∃ φ : Mat m r → Mat m r → Mat m r → ℝ, Specializes ρ φ ∧ Computes q ρ φ := by
  obtain ⟨ε, _, _, γ, V, W, h⟩ := exists_witness m r ρ hρ
  rintro ⟨φ, hφ, ok⟩
  let X := baseFrame m r
  let Y := endFrame m r ε
  let H := initialVector m r
  let f := fun s => q.read X (Y s) (γ s) (V s) (W s)
  let g := fun s => φ X (Y s) H
  have he : f =ᶠ[𝓝 (0 : ℝ)] g := h.near.mono fun s hs =>
    (ok X (Y s) H h.point (h.endpoints s) h.tangent hs.1 _ _ _ hs.2).symm
  obtain ⟨hf, _, hn⟩ := h.excludes q
  have hg : AnalyticAt ℝ g 0 := hf.congr he
  have e : Mero.realGerm f hf = Mero.realGerm g hg :=
    Mero.ofAnalytic_eq_iff.mpr (he.fun_comp Complex.ofReal)
  apply hn
  change InInputs _ (Mero.realGerm f hf)
  rw [e]
  exact hφ X H Y h.point h.tangent h.endpoints h.elementary
    (h.near.mono fun _ hs => ⟨hs.1, _, _, _, hs.2⟩) (fun i j => h.analytic i j 0) hg

/-- The explicit finite-tower formulation. The number of adjunctions, their
types and even the ambient field may vary with the input arc. -/
theorem no_uniform_tower (m r : ℕ) (q : Quantity) (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ ∃ φ : Mat m r → Mat m r → Mat m r → ℝ,
      SpecializesWith FiniteFormula ρ φ ∧ Computes q ρ φ := by
  rintro ⟨φ, hφ, hc⟩
  apply no_uniform_formula m r q ρ hρ
  refine ⟨φ, ?_, hc⟩
  intro X H Y hX hH hY he hn ha hf
  exact (hφ X H Y hX hH hY he hn ha hf).inInputs

end Stiefel
