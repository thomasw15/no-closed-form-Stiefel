import Stiefel.PainleveLow
import Stiefel.PainleveHighRHS
import Stiefel.PainleveHigh
import Stiefel.Constants

/-!
# The six Painlevé equations under a change of independent variable

The parameters are constants of the ambient derivation. A solution evaluated
at `t` is recorded using the two coordinates `u` and `v = du/dt`. The first
identity `D u = D t * v` is kept separate. The second identity below includes
the factor `D t` from the chain rule. All denominators involving variable
quantities are required to be nonzero as elements of the field.
-/

noncomputable section
namespace Stiefel.Painleve

variable {E F : Type} [Field E] [Field F]

/-- The six standard normalizations of [DLMF §32.2](https://dlmf.nist.gov/32.2#i). -/
inductive Equation (D : Derivation ℤ E E) (t u v : E) : Prop where
  | one (hv : D v = D t * (6 * u ^ 2 + t))
  | two {a : E} (ha : D a = 0)
      (hv : D v = D t * (2 * u ^ 3 + t * u + a))
  | three {a b c d : E} (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0)
      (ht : t ≠ 0) (hu : u ≠ 0)
      (hv : D v = D t * (v ^ 2 / u - v / t + (a * u ^ 2 + b) / t + c * u ^ 3 + d / u))
  | four {a b : E} (ha : D a = 0) (hb : D b = 0) (hu : u ≠ 0)
      (hv : D v = D t * (v ^ 2 / (2 * u) + 3 / 2 * u ^ 3 + 4 * t * u ^ 2 +
        2 * (t ^ 2 - a) * u + b / u))
  | five {a b c d : E} (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0)
      (ht : t ≠ 0) (hu : u ≠ 0) (hu1 : u - 1 ≠ 0)
      (hv : D v = D t * rhs5 t u v a b c d)
  | six {a b c d : E} (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0)
      (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) (hu : u ≠ 0) (hu1 : u - 1 ≠ 0) (hut : u - t ≠ 0)
      (hv : D v = D t * rhs6 t u v a b c d)

variable {D : Derivation ℤ E E} {δ : Derivation ℤ F F} {t u v : E} {K : Subfield E}

namespace Equation

attribute [local simp] map_ofNat

/-- Differential field embeddings preserve the equations. -/
theorem map (he : Equation D t u v) (i : E →+* F) (hi : ∀ a, δ (i a) = i (D a)) :
    Equation δ (i t) (i u) (i v) := by
  have hc {x : E} (hx : D x = 0) : δ (i x) = 0 := by rw [hi, hx, map_zero]
  have hn {x : E} (hx : x ≠ 0) : i x ≠ 0 := (map_ne_zero_iff i i.injective).mpr hx
  have hs {x : E} (hx : x - 1 ≠ 0) : i x - 1 ≠ 0 := by simpa using hn hx
  cases he with
  | one hv => apply one; simp [hi, hv]
  | two ha hv => apply two (hc ha); simp [hi, hv]
  | three ha hb hγ hd ht hu hv =>
    apply three (hc ha) (hc hb) (hc hγ) (hc hd) (hn ht) (hn hu)
    simp [hi, hv]
  | four ha hb hu hv =>
    apply four (hc ha) (hc hb) (hn hu)
    simp [hi, hv]
  | five ha hb hγ hd ht hu hu1 hv =>
    apply five (hc ha) (hc hb) (hc hγ) (hc hd) (hn ht) (hn hu) (hs hu1)
    simp [hi, hv, rhs5]
  | six ha hb hγ hd ht ht1 hu hu1 hut hv =>
    apply six (hc ha) (hc hb) (hc hγ) (hc hd) (hn ht) (hs ht1) (hn hu) (hs hu1)
      (by simpa using hn hut)
    simp [hi, hv, rhs6]

/-- Reflect an equation when every constant upstairs has a preimage. -/
theorem of_map (i : E →+* F) (hi : ∀ a, δ (i a) = i (D a))
    (he : Equation δ (i t) (i u) (i v)) (hc : ∀ a, δ a = 0 → a ∈ i.range) :
    Equation D t u v := by
  have lift {a : F} (ha : δ a = 0) : ∃ x, D x = 0 ∧ i x = a := by
    obtain ⟨x, hx⟩ := hc a ha
    exact ⟨x, i.injective (by rw [← hi, hx, ha, map_zero]), hx⟩
  have hn {x : E} (hx : i x ≠ 0) : x ≠ 0 := (map_ne_zero_iff i i.injective).mp hx
  have hs {x : E} (hx : i x - 1 ≠ 0) : x - 1 ≠ 0 := hn (by simpa using hx)
  cases he with
  | one hv =>
    apply one
    apply i.injective
    simpa [hi] using hv
  | two ha hv =>
    obtain ⟨a, ha', rfl⟩ := lift ha
    apply two ha'
    apply i.injective
    simpa [hi] using hv
  | three ha hb hγ hd ht hu hv =>
    obtain ⟨a, ha', rfl⟩ := lift ha
    obtain ⟨b, hb', rfl⟩ := lift hb
    obtain ⟨c, hc', rfl⟩ := lift hγ
    obtain ⟨d, hd', rfl⟩ := lift hd
    apply three ha' hb' hc' hd' (hn ht) (hn hu)
    apply i.injective
    simpa [hi] using hv
  | four ha hb hu hv =>
    obtain ⟨a, ha', rfl⟩ := lift ha
    obtain ⟨b, hb', rfl⟩ := lift hb
    apply four ha' hb' (hn hu)
    apply i.injective
    simpa [hi] using hv
  | five ha hb hγ hd ht hu hu1 hv =>
    obtain ⟨a, ha', rfl⟩ := lift ha
    obtain ⟨b, hb', rfl⟩ := lift hb
    obtain ⟨c, hc', rfl⟩ := lift hγ
    obtain ⟨d, hd', rfl⟩ := lift hd
    apply five ha' hb' hc' hd' (hn ht) (hn hu) (hs hu1)
    apply i.injective
    simpa [hi, rhs5] using hv
  | six ha hb hγ hd ht ht1 hu hu1 hut hv =>
    obtain ⟨a, ha', rfl⟩ := lift ha
    obtain ⟨b, hb', rfl⟩ := lift hb
    obtain ⟨c, hc', rfl⟩ := lift hγ
    obtain ⟨d, hd', rfl⟩ := lift hd
    apply six ha' hb' hc' hd' (hn ht) (hs ht1) (hn hu) (hs hu1)
      (hn (by simpa using hut))
    apply i.injective
    simpa [hi, rhs6] using hv

local macro "field_mem" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact ofNat_mem _ _
    | exact zero_mem _
    | exact one_mem _
    | apply add_mem
    | apply sub_mem
    | apply mul_mem
    | apply div_mem
    | apply pow_mem)

/-- The second derivative belongs to every field containing all the inputs. -/
theorem mem (he : Equation D t u v) (hc : constants D ≤ K) (ht : t ∈ K) (hdt : D t ∈ K)
    (hu : u ∈ K) (hv : v ∈ K) : D v ∈ K := by
  have h {a : E} (ha : D a = 0) : a ∈ K := hc ha
  cases he with
  | one e => rw [e]; field_mem
  | two ha e =>
    have ha' := h ha
    rw [e]
    field_mem
  | four ha hb _ e =>
    have ha' := h ha
    have hb' := h hb
    rw [e]
    field_mem
  | three ha hb hγ hd _ _ e =>
    have ha' := h ha
    have hb' := h hb
    have hc' := h hγ
    have hd' := h hd
    rw [e]
    field_mem
  | five ha hb hγ hd _ _ _ e =>
    have ha' := h ha
    have hb' := h hb
    have hc' := h hγ
    have hd' := h hd
    rw [e, rhs5]
    field_mem
  | six ha hb hγ hd _ _ _ _ _ e =>
    have ha' := h ha
    have hb' := h hb
    have hc' := h hγ
    have hd' := h hd
    rw [e, rhs6]
    field_mem

end Equation

namespace Place

variable (P : Place D K)

private lemma ord_smul {c : E} (hc : c ∈ K) (hc0 : c ≠ 0) (x : E) :
    P.ord ((c • D : Derivation ℤ E E) x) = P.ord (D x) := by
  change P.ord (c * D x) = _
  by_cases h : D x = 0
  · rw [h, mul_zero]
  rw [P.ord_mul hc0 h, P.base hc, zero_add]

/-- Normalizing the derivation by a nonzero element of the base field
leaves the order and its differentiation laws unchanged. -/
private def rescale {c : E} (hc : c ∈ K) (hc0 : c ≠ 0) : Place (c • D) K where
  ord := P.ord
  ord_mul := P.ord_mul
  ord_add := P.ord_add
  base := P.base
  stable := fun x hx => K.mul_mem hc (P.stable x hx)
  ord_deriv := fun h => (P.ord_smul hc hc0 _).trans (P.ord_deriv h)
  deriv_ne := fun h => mul_ne_zero hc0 (P.deriv_ne h)
  deriv_unit := fun h => (P.deriv_unit h).trans_eq (P.ord_smul hc hc0 _).symm

private lemma good_of_rescale {c x : E} (hc : c ∈ K) (hc0 : c ≠ 0)
    (h : (P.rescale hc hc0).Good x) : P.Good x := by
  let Q := P.rescale hc hc0
  apply P.good_system {y | Q.Good y} (fun y hy => hy 0) _ x h
  intro R hK hS _ y hy
  have he : D y = c⁻¹ * (c • D : Derivation ℤ E E) y := (inv_mul_cancel_left₀ hc0 _).symm
  rw [he]
  exact R.mul_mem (hK _ (K.inv_mem hc)) (hS _ (Q.good_deriv hy))

private lemma frac_of_rescale {c x : E} (hc : c ∈ K) (hc0 : c ≠ 0)
    (h : (P.rescale hc hc0).Frac x) : P.Frac x := by
  obtain ⟨a, b, ha, hb, hn, he⟩ := h
  exact ⟨a, b, P.good_of_rescale hc hc0 ha, P.good_of_rescale hc hc0 hb, hn, he⟩

end Place

/-- Every Painlevé solution, including after composition with a nonconstant
parameter from the base field, belongs to the fraction field of the regular
differential ring at this place. -/
theorem Equation.frac [CharZero E] (he : Equation D t u v) (P : Place D K)
    (hc : constants D ≤ K) (ht : t ∈ K) (hdt : D t ≠ 0) (hu : D u = D t * v) :
    P.Frac u := by
  have hk := K.inv_mem (P.stable t ht)
  have hn := inv_ne_zero hdt
  let δ : Derivation ℤ E E := (D t)⁻¹ • D
  let Q := P.rescale hk hn
  have dt : δ t = 1 := inv_mul_cancel₀ hdt
  have cancel {x z : E} (h : D x = D t * z) : δ x = z := by
    change (D t)⁻¹ * D x = z
    rw [h, inv_mul_cancel_left₀ hdt]
  have base {x : E} (h : D x = 0) : x ∈ K := hc h
  have dc {x : E} (h : D x = 0) : δ x = 0 := by
    change (D t)⁻¹ * D x = 0
    rw [h, mul_zero]
  apply P.frac_of_rescale hk hn
  cases he with
  | one e => exact Q.one ht dt (cancel hu) (cancel e)
  | two ha e => exact Q.two ht dt (cancel hu) (base ha) (dc ha) (cancel e)
  | three ha hb hγ hd ht0 hu0 e =>
    exact Q.three ht dt (cancel hu) (base ha) (dc ha) (base hb) (dc hb)
      (base hγ) (dc hγ) (base hd) (dc hd) ht0 hu0 (cancel e)
  | four ha hb hu0 e =>
    exact Q.four ht dt (cancel hu) (base ha) (dc ha) (base hb) (dc hb) hu0 (cancel e)
  | five ha hb hγ hd ht0 hu0 hu1 e =>
    exact Q.five ht dt (cancel hu) (base ha) (dc ha) (base hb) (dc hb)
      (base hγ) (dc hγ) (base hd) (dc hd) ht0 hu0 hu1 (cancel e)
  | six ha hb hγ hd ht0 ht1 hu0 hu1 hut e =>
    exact Q.six ht dt (cancel hu) (base ha) (dc ha) (base hb) (dc hb)
      (base hγ) (dc hγ) (base hd) (dc hd) ht0 ht1 hu0 hu1 hut (cancel e)

end Stiefel.Painleve
