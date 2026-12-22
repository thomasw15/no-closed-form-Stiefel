import Stiefel.PainleveLowCharts
import Stiefel.PainlevePlace

/-!
# Local regularization of Painlevé I–IV

For each differential place trivial on the base field, the solution is a
fraction of elements whose iterated derivatives are regular. The proof uses
the finite and reciprocal charts from `PainleveLowCharts`. No hypotheses on
the leading coefficients or on the pole orders of the solution are needed.
-/

noncomputable section
namespace Stiefel.Painleve.Place

variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}
variable (P : Place D K) {t u v a b c d : E}

/-- The order ring need not itself be closed under differentiation. -/
private def orderRing : Subring E where
  carrier := {x | P.Reg x}
  add_mem' := P.reg_add
  mul_mem' := P.reg_mul
  neg_mem' := P.reg_neg
  zero_mem' := P.reg_of_mem (zero_mem _)
  one_mem' := P.reg_of_mem (one_mem _)

/-- A triangular regular chart. First exclude a pole in the energy `h`,
then in the velocity coordinate `y`. The full triple is now regular and
its differential equations preserve the generated ring. -/
private theorem triangular {w y h : E} (hw : P.Reg w) (dw : D w = y ∨ D w = -y)
    (dh : D h = a * h + b) (dy : D y = c * y + d)
    (ph : ∀ R : Subring E, (∀ x ∈ K, x ∈ R) → w ∈ R → a ∈ R ∧ b ∈ R)
    (py : ∀ R : Subring E, (∀ x ∈ K, x ∈ R) → w ∈ R → h ∈ R → c ∈ R ∧ d ∈ R) :
    P.Good w := by
  have hr : ∀ x ∈ K, x ∈ P.orderRing := fun _ hx => P.reg_of_mem hx
  have hab := ph _ hr hw
  have hh := P.reg_linear hab.1 hab.2 dh
  have hcd := py _ hr hw hh
  have hy := P.reg_linear hcd.1 hcd.2 dy
  apply P.good_system {w, h, y} _ _ w (by simp)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  · intro R hK hS _ x hx
    have ww := hS w (by simp)
    have wh := hS h (by simp)
    have wy := hS y (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · rcases dw with hw'|hw'
      · rw [hw']; exact wy
      · rw [hw']; exact neg_mem wy
    · rw [dh]
      obtain ⟨ha, hb⟩ := ph R hK ww
      exact add_mem (mul_mem ha wh) hb
    · rw [dy]
      obtain ⟨hc, hd⟩ := py R hK ww wh
      exact add_mem (mul_mem hc wy) hd

private theorem finite_polynomial (hu : D u = v) (h : P.Reg u)
    (hv : ∀ R : Subring E, (∀ x ∈ K, x ∈ R) → u ∈ R → D v ∈ R) : P.Good u := by
  apply P.triangular (h := 0) (a := 0) (b := 0) (c := 0) (d := D v) h (.inl hu)
    (by simp) (by simp)
  · exact fun _ _ _ => ⟨zero_mem _, zero_mem _⟩
  · exact fun R hK hu _ => ⟨zero_mem _, hv R hK hu⟩

private theorem regular_reciprocal (h : ¬ P.Reg u) : P.Reg u⁻¹ := by
  unfold Reg at *
  rw [P.ord_inv]
  exact neg_nonneg.mpr (le_of_not_ge h)

private theorem frac_reciprocal (h : P.Good u⁻¹) : P.Frac u := by
  simpa only [inv_inv] using P.frac_inv (P.frac_good h)

local macro "poly_mem" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact ofNat_mem _ _
    | exact zero_mem _
    | exact one_mem _
    | apply And.intro
    | apply add_mem
    | apply sub_mem
    | apply mul_mem
    | apply neg_mem
    | apply pow_mem)

theorem one (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (hv : D v = 6 * u ^ 2 + t) : P.Frac u := by
  by_cases h : P.Reg u
  · apply P.frac_good
    apply P.finite_polynomial hu h
    intro R hK hw
    rw [hv]
    have := hK _ ht
    poly_mem
  · have hu0 : u ≠ 0 := fun e => h (e.symm ▸ P.reg_of_mem (zero_mem _))
    obtain ⟨h₁, dh, dy⟩ := Low.one_pole hdt hu hu0 hv
    apply P.frac_reciprocal
    apply P.triangular (P.regular_reciprocal h) (.inr (Low.reciprocal hu)) dh dy
    · intro R hK hw
      have := hK _ ht
      poly_mem
    · intro R hK hw hh
      have := hK _ ht
      poly_mem

theorem two (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (ha : a ∈ K) (hda : D a = 0) (hv : D v = 2 * u ^ 3 + t * u + a) : P.Frac u := by
  by_cases h : P.Reg u
  · apply P.frac_good
    apply P.finite_polynomial hu h
    intro R hK hw
    rw [hv]
    have ht' := hK _ ht
    have ha' := hK _ ha
    poly_mem
  · have hu0 : u ≠ 0 := fun e => h (e.symm ▸ P.reg_of_mem (zero_mem _))
    obtain ⟨h₂, dh, dy⟩ := Low.two_pole hdt hu hda hu0 hv
    apply P.frac_reciprocal
    apply P.triangular (P.regular_reciprocal h) (.inr (Low.reciprocal hu)) dh dy
    · intro R hK hw
      have := hK _ ha
      poly_mem
    · intro R hK hw hh
      have ht' := hK _ ht
      have ha' := hK _ ha
      poly_mem

private theorem bounded_three (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (ha : a ∈ K) (hda : D a = 0) (hb : b ∈ K) (hdb : D b = 0)
    (hc : c ∈ K) (hdc : D c = 0) (hdd : D d = 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (hv : D v = v ^ 2 / u - v / t + (a * u ^ 2 + b) / t + c * u ^ 3 + d / u)
    (h : P.Reg u) : P.Good u := by
  obtain ⟨h₃, dh, dy⟩ := Low.three_finite hdt hu hda hdb hdc hdd ht0 hu0 hv
  apply P.triangular (a := 0) (b := -4 * a * u - 4 * t * c * u ^ 2)
    (h := h₃) h (.inl hu) (by simpa using dh) dy
  · intro R hK hw
    have ht' := hK _ ht
    have ha' := hK _ ha
    have hc' := hK _ hc
    poly_mem
  · intro R hK hw hh
    have ht' := hK _ (K.inv_mem ht)
    have ha' := hK _ ha
    have hb' := hK _ hb
    have hc' := hK _ hc
    poly_mem

theorem three (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (ha : a ∈ K) (hda : D a = 0) (hb : b ∈ K) (hdb : D b = 0)
    (hc : c ∈ K) (hdc : D c = 0) (hd : d ∈ K) (hdd : D d = 0)
    (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (hv : D v = v ^ 2 / u - v / t + (a * u ^ 2 + b) / t + c * u ^ 3 + d / u) :
    P.Frac u := by
  by_cases h : P.Reg u
  · exact P.frac_good (P.bounded_three ht hdt hu ha hda hb hdb hc hdc hdd ht0 hu0 hv h)
  apply P.frac_reciprocal
  exact P.bounded_three ht hdt (Low.reciprocal hu) (neg_mem hb) (by simp [hdb])
    (neg_mem ha) (by simp [hda]) (neg_mem hd) (by simp [hdd]) (d := -c) (by simp [hdc])
    ht0 (inv_ne_zero hu0) (Low.three_invert hu ht0 hu0 hv) (P.regular_reciprocal h)

theorem four [CharZero E] (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (ha : a ∈ K) (hda : D a = 0) (hb : b ∈ K) (hdb : D b = 0) (hu0 : u ≠ 0)
    (hv : D v = v ^ 2 / (2 * u) + 3 / 2 * u ^ 3 + 4 * t * u ^ 2 +
      2 * (t ^ 2 - a) * u + b / u) : P.Frac u := by
  by_cases h : P.Reg u
  · obtain ⟨h₄, dh, dy⟩ := Low.four_finite hdt hu hda hdb hu0 hv
    apply P.frac_good
    apply P.triangular (a := 0) (b := -2 * u ^ 2 - 4 * t * u) (h := h₄) (c := 0)
      (d := h₄ + 2 * u ^ 3 + 6 * t * u ^ 2 + 4 * (t ^ 2 - a) * u)
      h (.inl hu) (by simpa using dh) (by simpa using dy)
    · intro R hK hw
      have := hK _ ht
      poly_mem
    · intro R hK hw hh
      have ht' := hK _ ht
      have ha' := hK _ ha
      poly_mem
  · obtain ⟨h₄, dh, dy⟩ := Low.four_pole hdt hu hda hdb hu0 hv
    apply P.frac_reciprocal
    apply P.triangular (P.regular_reciprocal h) (.inr (Low.reciprocal hu)) dh dy
    · intro R hK hw
      have := hK _ hb
      poly_mem
    · intro R hK hw hh
      have ht' := hK _ ht
      have ha' := hK _ ha
      have hb' := hK _ hb
      poly_mem

end Stiefel.Painleve.Place
