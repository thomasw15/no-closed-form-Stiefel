import Stiefel.PainleveHighCharts
import Stiefel.PainlevePlace

/-!
# Regularity in the simple and double boundary charts

An affine equation for the corrected variable forces it to be regular.
The defining quadratic then forces the velocity to be regular. All three
coordinates consequently solve a regular system in the local ring.
-/

noncomputable section
namespace Stiefel.Painleve.Place

open High

variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}
variable (P : Place D K) {x v F A B C W p q : E}

private def regularRing : Subring E where
  carrier := {x | P.Reg x}
  add_mem' := P.reg_add
  mul_mem' := P.reg_mul
  neg_mem' := P.reg_neg
  zero_mem' := P.reg_of_mem (zero_mem _)
  one_mem' := P.reg_of_mem (one_mem _)

private lemma ringBase (x : E) (h : x ∈ K) : x ∈ P.regularRing := P.reg_of_mem h
private lemma ringInv (x : E) (_ : x ∈ P.regularRing) (h : P.ord x = 0) :
    x⁻¹ ∈ P.regularRing := P.reg_inv h

private lemma monic_reg {L N : E} (hl : P.Reg L) (hn : P.Reg N)
    (he : v ^ 2 = L * v + N) : P.Reg v := by
  by_contra h
  have hv := lt_of_not_ge (show ¬ 0 ≤ P.ord v from h)
  have hv0 := P.ne_of_ord hv.ne
  have hi : P.Reg v⁻¹ := by rw [Reg, P.ord_inv]; linarith
  have e : v = L + N * v⁻¹ := by field_simp; linear_combination he
  exact h (e.symm ▸ P.reg_add hl (P.reg_mul hn hi))

private lemma triangle {z : E} (hx : P.Reg x) (hv : P.Reg v) (hz : P.Reg z)
    (dx : D x = v)
    (hd : ∀ R : Subring E, (∀ y ∈ K, y ∈ R) → x ∈ R → v ∈ R → z ∈ R →
      (∀ y ∈ R, P.ord y = 0 → y⁻¹ ∈ R) → D v ∈ R ∧ D z ∈ R) : P.Good x := by
  apply P.good_system {x, v, z} _ _ x (by simp)
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · intro R hK hS hI y hy
    have hvR := hS v (by simp)
    obtain ⟨dv, dz⟩ := hd R hK (hS x (by simp)) hvR (hS z (by simp)) hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · rwa [dx]
    · assumption
    · assumption

/-- Prove membership using only ring operations and inverses that have
already been certified as regular in the chart. -/
macro "high_ring" : tactic =>
  `(tactic| (
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow] <;>
    repeat' first | assumption | apply And.intro | apply add_mem | apply sub_mem |
      apply neg_mem | apply mul_mem | apply pow_mem | apply one_mem | apply zero_mem |
      solve | simp))

variable [CharZero E]

theorem high_simple (hx : P.Reg x) (hx0 : x ≠ 0) (dx : D x = v)
    (dv : D v = simple x v F A B C) (hf : F ∈ K) (df : D F = 2 * B * F + x * W)
    (hr : ∀ R : Subring E, (∀ y ∈ K, y ∈ R) → x ∈ R →
      (∀ y ∈ R, P.ord y = 0 → y⁻¹ ∈ R) → A ∈ R ∧ B ∈ R ∧ C ∈ R ∧ W ∈ R) : P.Good x := by
  obtain ⟨ha, hb, hc, hw⟩ := hr P.regularRing P.ringBase hx P.ringInv
  let z := (v ^ 2 + F) / x
  have dz : D z = (2 * A * v + 2 * B) * z + (2 * C * v + W) :=
    simple_deriv D hx0 dx dv df
  have h2 := P.reg_of_mem (show (2 : E) ∈ K by simp)
  have hz := P.reg_affine_deriv hx dx (P.reg_mul h2 ha) (P.reg_mul h2 hb) (P.reg_mul h2 hc) hw dz
  have ev : v ^ 2 = x * z - F := by unfold z; rw [mul_div_cancel₀ _ hx0, add_sub_cancel_right]
  have hv := P.reg_of_sq (ev.symm ▸ P.reg_sub (P.reg_mul hx hz) (P.reg_of_mem hf))
  apply P.triangle hx hv hz dx
  intro R hK hX hV hZ hI
  obtain ⟨hA, hB, hC, hW⟩ := hr R hK hX hI
  have hi2 := hK _ (inv_mem (show (2 : E) ∈ K by simp))
  have ee : D v = (1 / 2 + A * x) * z + B * v + x * C := dv
  rw [ee, dz]
  high_ring

theorem high_double (hx : P.Reg x) (hx0 : x ≠ 0) (hy : x + 1 ≠ 0) (dx : D x = v)
    (dv : D v = double x v F p q C)
    (hf : F ∈ K) (hp : p ∈ K) (hq : q ∈ K)
    (df : D F = 0) (dp : D p = p ^ 2 / 2) (dq : D q = p * q / 2 - p * F)
    (hr : ∀ R : Subring E, (∀ y ∈ K, y ∈ R) → x ∈ R →
      (∀ y ∈ R, P.ord y = 0 → y⁻¹ ∈ R) → (x + 1)⁻¹ ∈ R ∧ C ∈ R) : P.Good x := by
  let z := (v ^ 2 + F + p * x * v + q * x) / x ^ 2
  let a := 1 / (2 * (x + 1))
  have dz : D z = (2 * a * v + p * (1 - a * x)) * z +
      ((2 * C + a * p ^ 2) * v + p * (x * C + 2 * a * (q - F))) :=
    double_deriv D hx0 hy dx dv df dp dq
  have coeff (R : Subring E) (hK : ∀ y ∈ K, y ∈ R) (hX : x ∈ R)
      (hI : ∀ y ∈ R, P.ord y = 0 → y⁻¹ ∈ R) :
      2 * a ∈ R ∧ p * (1 - a * x) ∈ R ∧ 2 * C + a * p ^ 2 ∈ R ∧
      p * (x * C + 2 * a * (q - F)) ∈ R := by
    obtain ⟨hi, hC⟩ := hr R hK hX hI
    have hi2 := hK _ (inv_mem (show (2 : E) ∈ K by simp))
    have hp' := hK p hp
    have hq' := hK q hq
    have hf' := hK F hf
    unfold a
    high_ring
  obtain ⟨ha, hb, hc, hw⟩ := coeff P.regularRing P.ringBase hx P.ringInv
  have hz := P.reg_affine_deriv hx dx ha hb hc hw dz
  have he : v ^ 2 = -(p * x) * v + (x ^ 2 * z - F - q * x) := by
    unfold z
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hx0)]
    ring
  have hv := P.monic_reg (P.reg_neg (P.reg_mul (P.reg_of_mem hp) hx))
    (P.reg_sub (P.reg_sub (P.reg_mul (P.reg_pow hx 2) hz) (P.reg_of_mem hf))
      (P.reg_mul (P.reg_of_mem hq) hx)) he
  apply P.triangle hx hv hz dx
  intro R hK hX hV hZ hI
  obtain ⟨hA, hB, hC, hW⟩ := coeff R hK hX hI
  refine ⟨?_, ?_⟩
  swap
  · rw [dz]
    exact add_mem (mul_mem (add_mem (mul_mem hA hV) hB) hZ) (add_mem (mul_mem hC hV) hW)
  obtain ⟨hi, hC'⟩ := hr R hK hX hI
  have hi2 := hK _ (inv_mem (show (2 : E) ∈ K by simp))
  have hp' := hK p hp
  have hq' := hK q hq
  have ev : D v = x * (1 + a * x) * z + (-p / 2 - p * x / (2 * (x + 1))) * v -
      q / 2 + x ^ 2 * C := dv
  rw [ev]
  unfold a
  high_ring

end Stiefel.Painleve.Place
