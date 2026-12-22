import Stiefel.PainlevePlace
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Integer orders in a regular differential field

An element whose successive derivatives are regular has natural order.
Consequently the fraction field of the regular differential ring has
integer orders, and so does every derivative in that field.
-/

noncomputable section
namespace Stiefel.Painleve.Place
open IntermediateField

variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}
variable (P : Place D K) {x u v w : E}

theorem good_order (hx : P.Good x) : ∃ m : ℕ, P.ord x = m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (P.ord x)
  induction n generalizing x with
  | zero =>
    have h : 0 ≤ P.ord x := hx 0
    exact False.elim (h.not_gt (by simpa using hn))
  | succ n ih =>
    by_cases he : P.ord x = 0
    · exact ⟨0, by simpa using he⟩
    have hd := P.ord_deriv he
    rw [Nat.cast_succ] at hn
    obtain ⟨m, hm⟩ := ih (P.good_deriv hx) (by linarith)
    exact ⟨m + 1, by rw [Nat.cast_succ]; linarith⟩

theorem frac_order (hx : P.Frac x) : ∃ m : ℤ, P.ord x = m := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  obtain ⟨i, hi⟩ := P.good_order ha
  obtain ⟨j, hj⟩ := P.good_order hb
  refine ⟨(i : ℤ) - j, ?_⟩
  rw [div_eq_mul_inv, P.ord_mul ha0 (inv_ne_zero hb0), P.ord_inv, hi, hj]
  simp [sub_eq_add_neg]

theorem frac_pair (hu : P.Frac u) (hv : P.Frac v) (hw : w ∈ K⟮u,v⟯) : P.Frac w := by
  induction hw using IntermediateField.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> assumption
  | algebraMap a => exact P.frac_of_mem a.property
  | add _ _ _ _ ha hb => exact P.frac_add ha hb
  | mul _ _ _ _ ha hb => exact P.frac_mul ha hb
  | inv _ _ ha => exact P.frac_inv ha

theorem frac_not_half (hu : P.Frac u) (hv : P.Frac v) (hw : w ∈ K⟮u,v⟯)
    (h : P.ord (D w) = -(1 / 2)) : False := by
  obtain ⟨m, hm⟩ := P.frac_order (P.frac_deriv (P.frac_pair hu hv hw))
  have l : (-1 : ℚ) < m := by linarith
  have r : (m : ℚ) < 0 := by linarith
  have hl : (-1 : ℤ) < m := by exact_mod_cast l
  have hr : m < 0 := by exact_mod_cast r
  omega

end Stiefel.Painleve.Place
