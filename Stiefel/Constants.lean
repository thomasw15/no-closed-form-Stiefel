import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Field.Subfield.Basic

/-! # The field of constants of a derivation -/

namespace Stiefel
variable {E : Type*} [Field E]

def constants (D : Derivation ℤ E E) : Subfield E where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' := by intro a b ha hb; exact (map_add D a b).trans (by rw [ha, hb, add_zero])
  mul_mem' := by intro a b ha hb; exact (D.leibniz a b).trans (by rw [ha, hb, smul_zero, smul_zero, add_zero])
  neg_mem' := by intro a ha; exact (map_neg D a).trans (by rw [ha, neg_zero])
  inv_mem' := by intro a ha; exact (D.leibniz_inv a).trans (by rw [ha, smul_zero])

@[simp] theorem mem_constants {D : Derivation ℤ E E} {x : E} : x ∈ constants D ↔ D x = 0 := Iff.rfl

end Stiefel
