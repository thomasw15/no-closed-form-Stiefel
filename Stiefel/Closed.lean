import Stiefel.Constants
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Matrix.Basic

/-!
# The allowed operations

We describe closure by quantifying over all subfields closed under the
operations. Every finite expression belongs to every such subfield.
The linear rule allows solutions of systems of arbitrary finite size.
-/

namespace Stiefel
open IntermediateField

variable {E : Type} [Field E]

/-- A differential subfield containing the constants and closed under
algebraic extensions, first-order algebraic ODEs and finite linear systems
inside the specified ambient differential field. -/
structure FormulaClosed (D : Derivation ℤ E E) (K : Subfield E) : Prop where
  consts : constants D ≤ K
  stable : ∀ y ∈ K, D y ∈ K
  algebraic : ∀ y : E, IsAlgebraic K y → y ∈ K
  firstOrder : ∀ y : E, IsAlgebraic K⟮y⟯ (D y) → y ∈ K
  linear : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) E), (∀ j k, A j k ∈ K) →
    ∀ w : Fin n → E, (∀ j, D (w j) = ∑ k, A j k * w k) → ∀ j, w j ∈ K

/-- Membership in the least class generated from the parameter and constants
by the allowed operations in the ambient field. -/
def QuasiLiouvillian (D : Derivation ℤ E E) (s y : E) : Prop :=
  ∀ K : Subfield E, FormulaClosed D K → s ∈ K → y ∈ K

/-- Allow intermediate functions from any characteristic-zero differential
extension. The base field need only contain the target and parameter. -/
def Representable (D : Derivation ℤ E E) (s y : E) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (d : Derivation ℤ F F) (i : E →+* F),
    (∀ a, d (i a) = i (D a)) ∧ QuasiLiouvillian d (i s) (i y)

end Stiefel
