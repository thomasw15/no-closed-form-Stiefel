import Stiefel.PainleveConjDeriv

/-!
# The critical coordinate over the algebraic closure of K(x)

Translate b by an algebraic function H of x to obtain a coordinate T for
which the derivatives of the coefficient field, of T, and of a prescribed
nonconstant coefficient w are affine in 1/T. For T the nonzero coefficient
of 1/T follows from the algebraic-primitive obstruction for the second
logarithmic form. For w it follows by exchange of transcendence parameters.
-/

noncomputable section

namespace Stiefel
open IntermediateField
variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}

namespace PainleveConj

/-- Stability of the algebraic closure after adjoining a coordinate whose
derivative already belongs to the ground field. -/
private lemma stable_plus [CharZero E] {x : E} (hk : ∀ y ∈ K, D y ∈ K) (hx : D x ∈ K) :
    ∀ y ∈ plus K x, D y ∈ plus K x := by
  apply closure_stable
  intro y hy
  apply algebraic_of_mem
  change y ∈ K⟮x⟯ at hy
  change D y ∈ K⟮x⟯
  induction hy using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact base_le K K⟮a⟯ hx
  | algebraMap a => exact base_le K K⟮x⟯ (hk _ a.property)
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha hb hai hbi =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha hbi) (mul_mem hb hai)
  | inv a ha hi =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hi

variable [CharZero E]

/-- The derivative with respect to x detects every transcendental element
of the algebraic closure of K(x). -/
private lemma coeff_deriv_ne {x w : E} (δ : Derivation K E E) (dx : δ x = 1)
    (hw : Transcendental K w) (hw' : w ∈ plus K x) : δ w ≠ 0 := by
  intro dw
  have hk : K ≤ constants (δ.restrictScalars ℤ) :=
    fun _ hy ↦ δ.map_algebraMap (⟨_, hy⟩ : K)
  have dx0 : δ x = 0 := kill_acl (simple_le hk dw) (exchange hw hw')
  exact one_ne_zero (dx.symm.trans dx0)

/-- The translated coordinate cannot have a zero leading derivative. -/
private lemma shift_deriv_ne (p : Phase D) (hc : p.c ∈ K) (hx : Transcendental K p.x)
    (δ : Derivation K E E) (dx : δ p.x = 1) {H : E} (hH : H ∈ plus K p.x) :
    δ p.f / p.f + δ H ≠ 0 := by
  intro he
  let c : K := ⟨p.c, hc⟩
  have cn : c ≠ 0 := fun e ↦ p.c_ne (congrArg Subtype.val e)
  have cs : c ^ 2 ≠ 1 := fun e ↦ p.c_sq (congrArg Subtype.val e)
  have hp : IsAlgebraic K⟮p.x⟯ (-H) := mem_acl.mp (neg_mem hH)
  have prim : δ (-H) = algebraMap K E 0 * (δ p.x / p.x) +
      algebraMap K E 1 * (δ p.f / p.f) := by
    rw [map_neg, map_zero, map_one, zero_mul, one_mul, zero_add]
    linear_combination -he
  exact one_ne_zero (residue_obstruction δ p.x p.f (-H) hx (by rw [dx]; exact one_ne_zero)
    p.f_ne c 0 1 cn cs p.curve hp prim).2

end PainleveConj
open PainleveConj

namespace Phase

/-- A transcendental local coordinate T with a simple pole in the derivative
of T and in that of any prescribed nonconstant algebraic function w of x. -/
theorem painleve_critical [CharZero E] (p : Phase D) (h : MaximalDifferentialField D p.x K)
    {w : E} (hw : Transcendental K w) (hw' : w ∈ plus K p.x) :
    ∃ T : E, Transcendental (plus K p.x) T ∧ p.b ∈ (plus K p.x)⟮T⟯ ∧
      (∀ y ∈ plus K p.x, ∃ a ∈ plus K p.x, ∃ b ∈ plus K p.x, D y = a + b / T) ∧
      (∃ a ∈ plus K p.x, ∃ b ∈ plus K p.x, b ≠ 0 ∧ D T = a + b / T) ∧
      (∃ a ∈ plus K p.x, ∃ b ∈ plus K p.x, b ≠ 0 ∧ D w = a + b / T) := by
  let C := plus K p.x
  obtain ⟨δ, dx⟩ := exists_partial h.trans
  let d := δ.restrictScalars ℤ
  have dk (y : E) (hy : y ∈ K) : d y = 0 := δ.map_algebraMap (⟨y, hy⟩ : K)
  have ds : ∀ y ∈ C, δ y ∈ C := stable_plus (D := d)
    (fun y hy ↦ by rw [dk y hy]; exact zero_mem K) (show d p.x ∈ K by
      rw [show d p.x = 1 from dx]; exact one_mem K)
  let D₀ := D - D p.x • d
  have ev (y : E) : D₀ y = D y - D p.x * δ y := by
    simp only [D₀, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
      d, Derivation.restrictScalars_apply]
  have k₀ (y : E) (hy : y ∈ K) : D₀ y ∈ K := by
    rw [ev, show δ y = 0 from dk y hy, mul_zero, sub_zero]
    exact h.stable y hy
  have x₀ : D₀ p.x = 0 := by rw [ev, dx, mul_one, sub_self]
  have c₀ : D₀ p.c = 0 := by
    rw [ev, show δ p.c = 0 from dk _ (h.consts p.dc), p.dc, mul_zero, sub_zero]
  have s₀ : ∀ y ∈ C, D₀ y ∈ C := stable_plus k₀ (by rw [x₀]; exact zero_mem K)
  obtain ⟨df, dg⟩ := kill_curve p D₀ c₀ x₀
  rw [ev, sub_eq_zero] at df dg
  have gn : δ p.g ≠ 0 := by
    intro hn
    exact p.dg (by rw [dg, hn, mul_zero])
  have cx : p.x ∈ C := plus_self K p.x
  obtain ⟨cf, cg⟩ := curve_mem p (plus_base K p.x (h.consts p.dc)) cx
  let H := (1 / p.x + p.g * (δ p.f / p.f)) / δ p.g
  have hH : H ∈ C := div_mem (add_mem (div_mem (one_mem C) cx)
    (mul_mem cg (div_mem (ds _ cf) cf))) (ds _ cg)
  let T := p.b + H
  have tt : Transcendental C T := by
    intro alg
    have lb : p.b ∈ C := by
      rw [show p.b = T - H by unfold T; rw [add_sub_cancel_right]]
      exact sub_mem (acl_map (K := C) le_rfl (mem_acl.mpr alg)) hH
    exact p.painleve_trans h (mem_acl.mp lb)
  have bt : p.b ∈ C⟮T⟯ := by
    rw [show p.b = T - H by unfold T; rw [add_sub_cancel_right]]
    exact sub_mem (mem_adjoin_simple_self _ _) (base_le C C⟮T⟯ hH)
  let A := p.i / δ p.g
  have an : A ≠ 0 := div_ne_zero p.i_ne gn
  have ca : A ∈ C := div_mem (plus_base K p.x (h.consts p.di)) (ds _ cg)
  have tn : T ≠ 0 := fun z ↦ tt (by rw [z]; exact isAlgebraic_zero)
  have db : D p.b = D p.x * (δ p.f / p.f) := by rw [p.logf, df, mul_div_assoc]
  have eq : D p.x = A / T := by
    apply (eq_div_iff tn).mpr
    unfold A T H
    have dr := p.dr
    rw [p.inverse, map_add, D.leibniz, smul_eq_mul, smul_eq_mul, p.logx, db, dg] at dr
    rw [show D p.x / p.x = D p.x * (1 / p.x) by rw [← mul_div_assoc, mul_one]] at dr
    rw [eq_div_iff gn, mul_assoc, add_mul, div_mul_cancel₀ _ gn]
    linear_combination dr
  have formula (y : E) : D y = D₀ y + A * δ y / T := by
    rw [ev, eq, div_mul_eq_mul_div, sub_add_cancel]
  refine ⟨T, tt, bt, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨D₀ y, s₀ y hy, A * δ y, mul_mem ca (ds _ hy), formula y⟩
  · refine ⟨D₀ H, s₀ H hH, A * (δ p.f / p.f + δ H),
      mul_mem ca (add_mem (div_mem (ds _ cf) cf) (ds _ hH)),
      mul_ne_zero an (shift_deriv_ne p (h.consts p.dc) h.trans δ dx hH), ?_⟩
    unfold T
    rw [map_add, db, eq, formula H]
    ring
  · exact ⟨D₀ w, s₀ w hw', A * δ w, mul_mem ca (ds _ hw'),
      mul_ne_zero an (coeff_deriv_ne δ dx hw hw'), formula w⟩

end Phase
end Stiefel
