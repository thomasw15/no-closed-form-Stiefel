import Stiefel.Closed
import Stiefel.Descent
import Stiefel.Linear
import Stiefel.Universal

/-!
# Excluding the inverse in arbitrary differential extensions

We enlarge an ambient field once to supply fundamental matrices. In that
larger field a maximal differential subfield keeping x transcendental is
closed under the first-order rule. The linear argument applies to each
system from the original field. Pulling the subfield back therefore gives
a subfield closed under all formula operations, still missing x.
-/

noncomputable section
open IntermediateField Polynomial

namespace Stiefel
variable {E F : Type} [Field E] [Field F] {D : Derivation ℤ E E} {d : Derivation ℤ F F}
  {K : Subfield E} {L : Subfield F}

def Phase.map (p : Phase D) (i : E →+* F) (hi : ∀ a, d (i a) = i (D a)) : Phase d where
  x := i p.x
  f := i p.f
  a := i p.a
  b := i p.b
  g := i p.g
  c := i p.c
  r := i p.r
  i := i p.i
  z := i p.z
  x_ne := (map_ne_zero_iff i i.injective).mpr p.x_ne
  f_ne := (map_ne_zero_iff i i.injective).mpr p.f_ne
  fdiff := by simpa using (map_ne_zero_iff i i.injective).mpr p.fdiff
  c_ne := (map_ne_zero_iff i i.injective).mpr p.c_ne
  c_sq := by rw [← map_pow, ← map_one i, Ne, i.injective.eq_iff]; exact p.c_sq
  dc := by rw [hi, p.dc, map_zero]
  di := by rw [hi, p.di, map_zero]
  i_ne := (map_ne_zero_iff i i.injective).mpr p.i_ne
  dr := by rw [hi, p.dr]
  dx := by rw [hi]; exact (map_ne_zero_iff i i.injective).mpr p.dx
  dg := by rw [hi]; exact (map_ne_zero_iff i i.injective).mpr p.dg
  curve := by simpa only [map_add, map_inv₀, map_mul] using congrArg i p.curve
  slope := by simpa only [map_sub, map_inv₀, map_mul] using congrArg i p.slope
  inverse := by rw [p.inverse, map_add, map_mul]
  logx := by rw [hi, hi, p.logx, map_div₀]
  logf := by rw [hi, hi, p.logf, map_div₀]

private theorem map_alg (i : E →+* F) (h : ∀ a ∈ K, i a ∈ L)
    {y : E} (hy : IsAlgebraic K y) : IsAlgebraic L (i y) := by
  let j : K →+* L := (i.comp K.subtype).codRestrict L (fun a => h _ a.property)
  obtain ⟨p, hp, he⟩ := hy
  refine ⟨p.map j, Polynomial.map_ne_zero hp, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at he
  have eq := p.hom_eval₂ (algebraMap K E) i y
  rw [he, map_zero] at eq
  exact eq.symm

private theorem map_first (i : E →+* F) (h : ∀ a ∈ K, i a ∈ L)
    {y z : E} (hz : IsAlgebraic K⟮y⟯ z) : IsAlgebraic L⟮i y⟯ (i z) := by
  apply map_alg (K := K⟮y⟯.toSubfield) (L := L⟮i y⟯.toSubfield) i _ hz
  intro a ha
  change a ∈ K⟮y⟯ at ha
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb =>
    obtain rfl := Set.mem_singleton_iff.mp hb
    exact mem_adjoin_simple_self _ _
  | algebraMap b => exact base_le L _ (h _ b.property)
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact inv_mem ha

/-- Pull back the formula rules. It suffices to solve the linear systems
whose coefficients originate in the smaller field. -/
private theorem pullback (i : E →+* F) (hi : ∀ a, d (i a) = i (D a))
    (hc : constants d ≤ L) (hd : ∀ y ∈ L, d y ∈ L)
    (ha : ∀ y : F, IsAlgebraic L y → y ∈ L)
    (hf : ∀ y : F, IsAlgebraic L⟮y⟯ (d y) → y ∈ L)
    (hl : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) E), (∀ j k, i (A j k) ∈ L) →
      ∀ w : Fin n → F, (∀ j, d (w j) = ∑ k, i (A j k) * w k) → ∀ j, w j ∈ L) :
    FormulaClosed D (L.comap i) where
  consts := by
    intro y hy
    apply hc
    rw [mem_constants, hi, mem_constants.mp hy, map_zero]
  stable y hy := by rw [Subfield.mem_comap, ← hi]; exact hd _ hy
  algebraic y hy := ha _ (map_alg (K := L.comap i) i (fun _ h => h) hy)
  firstOrder y hy := by
    apply hf (i y)
    rw [hi]
    exact map_first (K := L.comap i) i (fun _ h => h) hy
  linear n A hA w hw := by
    apply hl n A hA (fun j => i (w j))
    intro j
    rw [hi, hw, map_sum]
    simp only [map_mul]

theorem FormulaClosed.comap (h : FormulaClosed d L) (i : E →+* F)
    (hi : ∀ a, d (i a) = i (D a)) : FormulaClosed D (L.comap i) :=
  pullback i hi h.consts h.stable h.algebraic h.firstOrder
    (fun n A hA => h.linear n (A.map i) hA)

/-- An exclusion certificate, valid in every ambient differential field. -/
theorem Phase.excluding [CharZero E] (p : Phase D) :
    ∃ K : Subfield E, FormulaClosed D K ∧ p.x ∉ K := by
  obtain ⟨F, _, _, _, i, d, hi, hY⟩ := universal_extension D
  let q := p.map i hi
  obtain ⟨L, h⟩ := maximalDifferentialField_exists d q.x q.dx
  refine ⟨L.comap i, pullback i hi h.consts h.stable h.closed (q.firstOrder h) ?_, ?_⟩
  · intro n A hA w hw
    obtain ⟨Y, hu, he⟩ := hY n A
    exact h.linear (q.primitive h) (q.exponential h) (A.map i) Y hA hu he w hw
  · intro hx
    exact h.trans (algebraic_of_mem (K := L) (a := q.x) hx)

/-- Even intermediate functions from a larger differential field cannot
give a representation if every admissible field containing y contains x. -/
theorem Phase.exclude (p : Phase D) {s y : E}
    (hs : ∀ K : Subfield E, FormulaClosed D K → s ∈ K)
    (hy : ∀ K : Subfield E, FormulaClosed D K → y ∈ K → p.x ∈ K) :
    ¬ Representable D s y := by
  rintro ⟨F, _, _, d, i, hi, hall⟩
  obtain ⟨L, hL, hx⟩ := (p.map i hi).excluding
  have h := hL.comap i hi
  exact hx (hy _ h (hall L hL (hs _ h)))

end Stiefel
