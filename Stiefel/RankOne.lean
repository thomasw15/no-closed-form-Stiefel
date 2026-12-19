import Stiefel.Partial
import Stiefel.Residue
import Stiefel.Phase
import Stiefel.Constants

/-!
# The one-dimensional descent argument (Claim I in Lemma 3.2)

The commutator is determined by its value on a transcendence parameter.
The two errors in differentiating the logarithms then solve the same
homogeneous equation. Their ratio is constant, contradicting the
algebraic-primitive obstruction.
-/

noncomputable section
open IntermediateField Polynomial

namespace Stiefel
variable {E : Type} [Field E] {D : Derivation ℤ E E}

/-- Change the scalar ring of a derivation that kills a subfield. -/
def overField (d : Derivation ℤ E E) (K : Subfield E) (hk : ∀ y ∈ K, d y = 0) :
    Derivation K E E :=
  Derivation.mk' {
    toFun := d
    map_add' := map_add d
    map_smul' := by
      intro a b
      change d (a.val * b) = a.val * d b
      rw [d.leibniz, hk _ a.property, smul_zero, add_zero, smul_eq_mul]
  } d.leibniz

theorem zero_on_algebraic [CharZero E] {K : Subfield E}
    (d : Derivation ℤ E E) (hk : ∀ y ∈ K, d y = 0)
    {w : E} (hw : IsAlgebraic K w) : d w = 0 := by
  have hn := (minpoly.irreducible hw.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K w)
  have h := (overField d K hk).map_aeval (minpoly K w) w
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hn

private theorem kill_adjoin (K : Subfield E) {x : E} (d : Derivation ℤ E E)
    (hk : ∀ y ∈ K, d y = 0) (hx : d x = 0) : ∀ y ∈ K⟮x⟯, d y = 0 := by
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem a ha => obtain rfl := Set.mem_singleton_iff.mp ha; exact hx
  | algebraMap r => exact hk _ r.property
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mul a b _ _ ha hb => rw [d.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  | inv a _ ha => rw [d.leibniz_inv, ha, smul_zero]

private theorem commutator [CharZero E] {K : Subfield E} (hK : ∀ y ∈ K, D y ∈ K)
    (δ : Derivation K E E) {x : E} (hδ : δ x = 1) {w : E} (hw : IsAlgebraic K⟮x⟯ w) :
    D (δ w) = δ (D w) - δ (D x) * δ w := by
  let d := δ.restrictScalars ℤ
  let T := ⁅D, d⁆ + δ (D x) • d
  have hd (a : E) (ha : a ∈ K) : d a = 0 := δ.map_algebraMap (⟨a, ha⟩ : K)
  have hT (a : E) : T a = D (d a) - d (D a) + δ (D x) * d a := by
    simp only [T, Derivation.add_apply, Derivation.commutator_apply, Derivation.smul_apply,
      smul_eq_mul]
  have tk (a : E) (ha : a ∈ K) : T a = 0 := by
    rw [hT, hd a ha, hd _ (hK _ ha), map_zero, sub_zero, mul_zero, add_zero]
  have tx : T x = 0 := by
    rw [hT, show d x = 1 from hδ, D.map_one_eq_zero, mul_one, zero_sub]
    exact neg_add_cancel _
  have e := zero_on_algebraic (K := K⟮x⟯.toSubfield) T (kill_adjoin K T tk tx) hw
  rw [hT] at e
  change D (δ w) - δ (D w) + δ (D x) * δ w = 0 at e
  linear_combination e

private theorem defect [CharZero E] {K : Subfield E} (hK : ∀ y ∈ K, D y ∈ K)
    (δ : Derivation K E E) {x : E} (hδ : δ x = 1)
    {w a : E} (hw : IsAlgebraic K⟮x⟯ w) (ha : IsAlgebraic K⟮x⟯ a) (he : D a = D w / w) :
    D (δ a - δ w / w) = -δ (D x) * (δ a - δ w / w) := by
  rw [map_sub, commutator hK δ hδ ha, he, δ.leibniz_div, D.leibniz_div,
    commutator hK δ hδ hw]
  simp only [smul_eq_mul]
  by_cases hz : w = 0
  · simp [hz]
  field_simp
  ring

private theorem dependent {K : Subfield E} (hc : constants D ≤ K) {u v t : E}
    (hu : D u = t * u) (hv : D v = t * v) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a.val * u + b.val * v = 0 := by
  by_cases hz : v = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hz]⟩
  have he : D (u / v) = 0 := by
    rw [D.leibniz_div, hu, hv]
    simp only [smul_eq_mul]
    ring
  exact ⟨1, -⟨u / v, hc he⟩, Or.inl one_ne_zero, by
    change 1 * u + -(u / v) * v = 0
    rw [one_mul, neg_mul, div_mul_cancel₀ _ hz, add_neg_cancel]⟩

namespace Phase
variable [CharZero E] (p : Phase D)

/-- Two logarithms cannot both be algebraic over the one-parameter extension. -/
theorem obstruction {K : Subfield E} (hc : constants D ≤ K) (hK : ∀ y ∈ K, D y ∈ K)
    (hx : Transcendental K p.x) (hf : IsAlgebraic K⟮p.x⟯ p.f)
    (ha : IsAlgebraic K⟮p.x⟯ p.a) (hb : IsAlgebraic K⟮p.x⟯ p.b) : False := by
  obtain ⟨δ, hδ⟩ := exists_partial hx
  have ax : IsAlgebraic K⟮p.x⟯ p.x :=
    isAlgebraic_algebraMap (⟨_, mem_adjoin_simple_self K p.x⟩ : K⟮p.x⟯)
  obtain ⟨a, b, hn, h⟩ := dependent hc (defect hK δ hδ ax ha p.logx)
    (defect hK δ hδ hf hb p.logf)
  let c : K := ⟨p.c, hc p.dc⟩
  have cn : c ≠ 0 := fun he => p.c_ne (congrArg Subtype.val he)
  have cs : c ^ 2 ≠ 1 := fun he => p.c_sq (congrArg Subtype.val he)
  have alg (a : K) : IsAlgebraic K⟮p.x⟯ a.val :=
    (isAlgebraic_algebraMap (A := E) a).tower_top _
  have eq : δ (a.val * p.a + b.val * p.b) =
      a.val * (δ p.x / p.x) + b.val * (δ p.f / p.f) := by
    have z (r : K) : δ r.val = 0 := δ.map_algebraMap r
    rw [map_add, δ.leibniz, δ.leibniz, z, z, smul_zero, smul_zero, add_zero, add_zero,
      smul_eq_mul, smul_eq_mul]
    linear_combination h
  obtain ⟨h1, h2⟩ := residue_obstruction δ p.x p.f _ hx (hδ ▸ one_ne_zero : δ p.x ≠ 0)
    p.f_ne c a b cn cs p.curve (((alg a).mul ha).add ((alg b).mul hb)) eq
  exact hn.elim (· h1) (· h2)

end Phase
end Stiefel
