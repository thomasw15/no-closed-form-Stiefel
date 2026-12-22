import Stiefel.PainleveCritical
import Stiefel.PainleveConjugates
import Stiefel.PainleveEquations

/-!
# Reduction of a fixed Painlevé solution to the local obstruction

A solution and its derivative generate a differential field over K.
If the solution lies outside K, maximality forces x to be algebraic over
this field. The conjugate and critical-coordinate arguments then give
the precise hypotheses of the local obstruction.
-/

noncomputable section

namespace Stiefel
open IntermediateField

namespace Painleve

/-- Local form of the obstruction at T = 0. The field K is differential.
Derivatives on the coefficient field C are affine in 1/T, and the
derivatives of T and of a rational expression w both have a simple pole. -/
def LocalObstruction : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] {D : Derivation ℤ E E} {K C : Subfield E}
    [IsAlgClosed C] {s u v T w : E}, constants D ≤ K → (∀ a ∈ K, D a ∈ K) →
    K ≤ C → s ∈ K → D s = 1 → D u = v → Equation D s u v → w ∈ K⟮u,v⟯ →
    Transcendental C T → IsAlgebraic C⟮T⟯ u → IsAlgebraic C⟮T⟯ v →
    (∀ y ∈ C, ∃ a ∈ C, ∃ b ∈ C, D y = a + b / T) →
    (∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ D T = a + b / T) →
    (∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ D w = a + b / T) → False

variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}

/-- A Painlevé solution and its first derivative generate a differential field. -/
theorem Equation.stable {s u v : E} (he : Equation D s u v) (hc : constants D ≤ K)
    (hk : ∀ a ∈ K, D a ∈ K) (hs : s ∈ K) (hu : D u = v) :
    ∀ y ∈ K⟮u,v⟯, D y ∈ K⟮u,v⟯ := by
  have hl := base_le K K⟮u,v⟯
  have hv := he.mem (hc.trans hl) (hl hs) (hl (hk _ hs))
    (PainleveConj.left K u v) (PainleveConj.right K u v)
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl
    · rw [hu]; exact PainleveConj.right _ _ _
    · exact hv
  | algebraMap a => exact hl (hk _ a.property)
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha hb hai hbi =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha hbi) (mul_mem hb hai)
  | inv a ha hi =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hi

end Painleve

open PainleveConj Painleve

/-- A single fixed solution of any of the six Painlevé equations belongs to
the maximal differential field once the local obstruction is established. -/
theorem Phase.painleve_mem (lo : LocalObstruction) {E : Type} [Field E] [CharZero E]
    [IsAlgClosed E] {D : Derivation ℤ E E} {K : Subfield E} (p : Phase D)
    (h : MaximalDifferentialField D p.x K) {s u : E} (hs : D s = 1)
    (he : Equation D s u (D u)) : u ∈ K := by
  have sk : s ∈ K := p.primitive h s (by rw [hs]; exact one_mem K)
  have stable := he.stable h.consts h.stable sk rfl
  by_contra hu
  have hx : IsAlgebraic K⟮u,D u⟯ p.x := by
    by_contra hn
    exact hu (h.maximal _ (base_le K K⟮u,D u⟯) stable hn (left K u (D u)))
  obtain ⟨au, av⟩ := p.painleve_rank h u (D u) stable hx
  obtain ⟨w, hw, wt, wa⟩ := (p.painleve_coefficients h u (D u) stable hx).2
  obtain ⟨T, tt, bt, dc, dt, dw⟩ := p.painleve_critical h wt (mem_acl.mpr wa)
  let C := plus K p.x
  letI : IsAlgClosed C := IsAlgClosure.isAlgClosed
    (K := algebraicClosure K⟮p.x⟯.toSubfield E) K⟮p.x⟯.toSubfield
  have kC : K ≤ C := plus_base K p.x
  have incl : K⟮p.x,p.b⟯.toSubfield ≤ C⟮T⟯.toSubfield :=
    pair_le (kC.trans (base_le C _)) (base_le C _ (plus_self K p.x)) bt
  have lift := acl_map (incl.trans (into _))
  have tu : IsAlgebraic C⟮T⟯ u := mem_acl.mp (lift (mem_acl.mpr au))
  have tv : IsAlgebraic C⟮T⟯ (D u) := mem_acl.mp (lift (mem_acl.mpr av))
  exact lo h.consts h.stable kC sk hs rfl he hw tt tu tv dc dt dw

end Stiefel
