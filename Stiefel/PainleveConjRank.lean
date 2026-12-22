import Stiefel.Descent

/-!
# Two independent phase coordinates

If the two-generator field K(u,v) is differential and x is algebraic over it,
then x and b form a transcendence basis for its relative algebraic closure.
We give the exchange argument explicitly, so it also applies to a conjugate
of x in place of b.
-/

noncomputable section

namespace Stiefel
open IntermediateField
variable {E : Type} [Field E] {D : Derivation ℤ E E} {K L : Subfield E}

namespace PainleveConj

/-- The relative algebraic closure in the ambient differential field. -/
abbrev acl (K : Subfield E) := (algebraicClosure K E).toSubfield

lemma mem_acl {x : E} : x ∈ acl K ↔ IsAlgebraic K x := mem_algebraicClosure_iff

lemma into (K : Subfield E) : K ≤ acl K := base_le K _

lemma acl_map (h : K ≤ acl L) : acl K ≤ acl L := by
  intro x hx
  obtain ⟨p, hp, he⟩ := mem_acl.mp hx
  have ha : IsAlgebraic (algebraicClosure L E) x := by
    refine ⟨p.map (Subfield.inclusion h), Polynomial.map_ne_zero hp, ?_⟩
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_map]
    exact (Polynomial.eval_map_algebraMap p x).trans he
  exact mem_acl.mpr (isIntegral_trans x ha.isIntegral).isAlgebraic

lemma simple_le {x : E} (h : K ≤ L) (hx : x ∈ L) : K⟮x⟯.toSubfield ≤ L := by
  change K⟮x⟯ ≤ Subfield.extendScalars h
  exact adjoin_simple_le_iff.mpr hx

lemma pair_le {x y : E} (h : K ≤ L) (hx : x ∈ L) (hy : y ∈ L) : K⟮x,y⟯.toSubfield ≤ L := by
  change K⟮x,y⟯ ≤ Subfield.extendScalars h
  apply adjoin_le_iff.mpr
  rintro _ (rfl | rfl)
  · exact hx
  · exact hy

lemma left (K : Subfield E) (x y : E) : x ∈ K⟮x,y⟯.toSubfield :=
  IntermediateField.subset_adjoin K {x,y} (by simp)

lemma right (K : Subfield E) (x y : E) : y ∈ K⟮x,y⟯.toSubfield :=
  IntermediateField.subset_adjoin K {x,y} (by simp)

lemma self (K : Subfield E) (x : E) : x ∈ K⟮x⟯.toSubfield := mem_adjoin_simple_self _ _

/-- Algebraic closure after adjoining a single coordinate. -/
abbrev plus (K : Subfield E) (x : E) := acl K⟮x⟯.toSubfield

lemma plus_base (K : Subfield E) (x : E) : K ≤ plus K x := (base_le K _).trans (into _)

lemma plus_self (K : Subfield E) (x : E) : x ∈ plus K x := into _ (self K x)

lemma exchange {x y : E} (hx : Transcendental K x) (ha : x ∈ plus K y) :
    y ∈ plus K x := by
  by_cases hy : IsAlgebraic K y
  · exact acl_map (plus_base K x) (mem_acl.mpr hy)
  have ha' : IsAlgebraic K⟮y⟯ x := mem_acl.mp ha
  apply mem_acl.mpr
  change IsAlgebraic K⟮x⟯ y
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr
    (.adjoin_singleton hy hx (IntermediateField.isAlgebraic_adjoin_iff.mp ha'))

/-- Replace one of two given generators by a prescribed transcendental element. -/
private lemma replace_one {x u v : E} (ht : Transcendental K x)
    (hx : IsAlgebraic K⟮u,v⟯ x) :
    ∃ z, acl K⟮u,v⟯.toSubfield ≤ plus K⟮x⟯.toSubfield z := by
  let A := K⟮u⟯.toSubfield
  let B := K⟮x⟯.toSubfield
  have hb : K ≤ B := base_le K _
  have ha : K ≤ A := base_le K _
  by_cases hxu : x ∈ plus K u
  · have hu : u ∈ acl B := exchange ht hxu
    exact ⟨v, acl_map (pair_le (hb.trans (plus_base B v))
      (acl_map (plus_base B v) hu) (plus_self B v))⟩
  · have hxa : Transcendental A x := fun h ↦ hxu (mem_acl.mpr h)
    have hxv : x ∈ plus A v :=
      acl_map (pair_le (ha.trans (plus_base A v))
        (plus_base A v (self K u)) (plus_self A v)) (mem_acl.mpr hx)
    have hk : K ≤ plus B u := hb.trans (plus_base B u)
    have hsub : plus A x ≤ plus B u := acl_map (simple_le (simple_le hk (plus_self B u))
      (plus_base B u (self K x)))
    exact ⟨u, acl_map (pair_le hk (plus_self B u) (hsub (exchange hxa hxv)))⟩

lemma rank {x u v z : E} (ht : Transcendental K x) (hx : IsAlgebraic K⟮u,v⟯ x)
    (hz : z ∈ acl K⟮u,v⟯.toSubfield) (htz : Transcendental K⟮x⟯ z) :
    acl K⟮u,v⟯.toSubfield ≤ plus K⟮x⟯.toSubfield z := by
  obtain ⟨r, hr⟩ := replace_one ht hx
  have hrz : r ∈ plus K⟮x⟯.toSubfield z := exchange (K := K⟮x⟯.toSubfield) htz (hr hz)
  exact hr.trans (acl_map (simple_le (plus_base _ _) hrz))

lemma curve_mem (p : Phase D) (hc : p.c ∈ acl L) (hx : p.x ∈ acl L) :
    p.f ∈ acl L ∧ p.g ∈ acl L := by
  have hf : p.f ∈ acl L := by
    apply acl_map (K := acl L) le_rfl
    apply mem_acl.mpr
    apply reciprocal_root p.f_ne
    rw [p.curve]
    exact mul_mem hc (add_mem hx (inv_mem hx))
  refine ⟨hf, ?_⟩
  rw [show p.g = p.c * (p.x - p.x⁻¹) / (p.f - p.f⁻¹) from (eq_div_iff p.fdiff).mpr p.slope]
  exact div_mem (mul_mem hc (sub_mem hx (inv_mem hx))) (sub_mem hf (inv_mem hf))

lemma logs_mem [CharZero E] (p : Phase D) (h : MaximalDifferentialField D p.x K)
    (hk : K ≤ L) (hs : ∀ y ∈ L, D y ∈ L) (hx : IsAlgebraic L p.x) :
    p.a ∈ acl L ∧ p.b ∈ acl L := by
  have stable : ∀ y ∈ acl L, D y ∈ acl L :=
    closure_stable D L fun a ha ↦ algebraic_of_mem (hs a ha)
  have lx := mem_acl.mpr hx
  have lr := into L (hk (p.parameter h))
  obtain ⟨lf, lg⟩ := curve_mem p (into L (hk (h.consts p.dc))) lx
  have da : D p.a ∈ acl L := by rw [p.logx]; exact div_mem (stable _ lx) lx
  have db : D p.b ∈ acl L := by rw [p.logf]; exact div_mem (stable _ lf) lf
  have lb : p.b ∈ acl L := by
    have e : p.b = (D p.r - D p.a - p.g * D p.b) / D p.g := by
      apply (eq_div_iff p.dg).mpr
      rw [p.inverse, map_add, D.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact div_mem (sub_mem (sub_mem (stable _ lr) da) (mul_mem lg db)) (stable _ lg)
  refine ⟨?_, lb⟩
  rw [show p.a = p.r - p.g * p.b by rw [p.inverse, add_sub_cancel_right]]
  exact sub_mem lr (mul_mem lg lb)

end PainleveConj

open PainleveConj

namespace Phase
variable [CharZero E] (p : Phase D)

/-- The second logarithm is transcendental over K(x). -/
theorem painleve_trans (h : MaximalDifferentialField D p.x K) :
    Transcendental K⟮p.x⟯ p.b := by
  intro hb
  have lb : p.b ∈ plus K p.x := mem_acl.mpr hb
  obtain ⟨lf, lg⟩ := curve_mem p (plus_base K p.x (h.consts p.dc)) (plus_self K p.x)
  have la : p.a ∈ plus K p.x := by
    rw [show p.a = p.r - p.g * p.b by rw [p.inverse, add_sub_cancel_right]]
    exact sub_mem (plus_base K p.x (p.parameter h)) (mul_mem lg lb)
  exact p.obstruction h.consts h.stable h.trans (mem_acl.mp lf) (mem_acl.mp la) hb

/-- Both generators are algebraic over the phase coordinates x and b. -/
theorem painleve_rank (h : MaximalDifferentialField D p.x K) (u v : E)
    (hs : ∀ y ∈ K⟮u,v⟯, D y ∈ K⟮u,v⟯) (hx : IsAlgebraic K⟮u,v⟯ p.x) :
    IsAlgebraic K⟮p.x,p.b⟯ u ∧ IsAlgebraic K⟮p.x,p.b⟯ v := by
  have lb := (logs_mem p h (base_le K K⟮u,v⟯) hs hx).2
  have hr := rank h.trans hx lb (p.painleve_trans h)
  have hk := (base_le K K⟮p.x,p.b⟯).trans (into _)
  have hi : plus K⟮p.x⟯.toSubfield p.b ≤ acl K⟮p.x,p.b⟯.toSubfield :=
    acl_map (simple_le (simple_le hk (into _ (left K _ _))) (into _ (right K _ _)))
  exact ⟨mem_acl.mp (hi (hr (into _ (left K u v)))), mem_acl.mp (hi (hr (into _ (right K u v))))⟩

end Phase
end Stiefel
