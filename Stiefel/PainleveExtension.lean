import Stiefel.PainleveLocal
import Stiefel.Extension
import Stiefel.Tower

/-!
# Exclusion over a fixed Painlevé solution

Enlarge the ambient field to obtain fundamental matrices for every linear
system over the original field. The maximal differential field in this
extension contains the fixed solution and misses the inverse x. Pulling it
back provides all formula rules, with the fixed solution among the inputs.
-/

noncomputable section

namespace Stiefel.Painleve
open IntermediateField PainleveConj

private lemma map_algebraicity {E F : Type} [Field E] [Field F]
    {K : Subfield E} {L : Subfield F} (i : E →+* F) (h : K ≤ L.comap i)
    {y : E} (hy : IsAlgebraic K y) : IsAlgebraic L (i y) := by
  let j : K →+* L := (i.comp K.subtype).codRestrict L fun a ↦ h a.property
  exact hy.ringHom_of_comp_eq j i j.injective rfl

/-- The formula rules can be closed in an ambient subfield containing the
fixed solution while keeping the inverse x outside it. -/
theorem excluding {E : Type} [Field E] [CharZero E]
    {D : Derivation ℤ E E} (p : Phase D) {s u : E} (hs : D s = 1)
    (he : Equation D s u (D u)) :
    ∃ K : Subfield E, FormulaClosed D K ∧ u ∈ K ∧ p.x ∉ K := by
  obtain ⟨F, _, _, _, i, d, hi, hY⟩ := universal_extension D
  let q := p.map i hi
  obtain ⟨L, h⟩ := maximalDifferentialField_exists d q.x q.dx
  have hs' : d (i s) = 1 := by rw [hi, hs, map_one]
  have he' : Equation d (i s) (i u) (d (i u)) := by rw [hi]; exact he.map i hi
  have hu := q.painleve_mem localObstruction h hs' he'
  refine ⟨L.comap i, ?_, hu, fun hx ↦ h.trans (algebraic_of_mem (K := L) (a := q.x) hx)⟩
  constructor
  · intro y hy
    apply h.consts
    rw [mem_constants, hi, mem_constants.mp hy, map_zero]
  · intro y hy
    rw [Subfield.mem_comap, ← hi]
    exact h.stable _ hy
  · intro y hy
    exact h.closed _ (map_algebraicity i le_rfl hy)
  · intro y hy
    apply q.firstOrder h (i y)
    rw [hi]
    have inc : L.comap i ≤ L⟮i y⟯.toSubfield.comap i := fun _ ha ↦ base_le L L⟮i y⟯ ha
    exact map_algebraicity (L := L⟮i y⟯.toSubfield) i
      (simple_le inc (show y ∈ L⟮i y⟯.toSubfield.comap i from self L (i y))) hy
  · intro n A hA w hw
    obtain ⟨Y, hunit, heq⟩ := hY n A
    apply h.linear (q.primitive h) (q.exponential h) (A.map i) Y hA hunit heq
      (fun j ↦ i (w j))
    intro j
    rw [hi, hw, map_sum]
    simp only [map_mul, Matrix.map_apply]

/-- In particular x is transcendental over the differential field generated
by the parameter s and the single fixed solution u. -/
theorem inverse_transcendental {E : Type} [Field E] [CharZero E]
    {D : Derivation ℤ E E} (p : Phase D) {s u : E} (hs : D s = 1)
    (he : Equation D s u (D u)) :
    Transcendental (differentialField D {s,u}) p.x := by
  obtain ⟨K, h, hu, hx⟩ := excluding p hs he
  have sk : s ∈ K := h.primitive (by rw [hs]; exact one_mem K)
  have inc : differentialField D {s,u} ≤ K := by
    apply differentialField.least h.consts h.stable
    rintro _ (rfl | rfl)
    · exact sk
    · exact hu
  intro ha
  exact hx (h.algebraic _ (mem_acl.mp (acl_map (inc.trans (into K)) (mem_acl.mpr ha))))

end Stiefel.Painleve
