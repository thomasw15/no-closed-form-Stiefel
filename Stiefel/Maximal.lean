import Stiefel.Constants
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring

/-!
# A maximal differential subfield over which the witness is transcendental

Finite polynomial support makes transcendence persist along chains. The
maximal subfield is relatively algebraically closed, since differentiation
of a separable minimal polynomial extends the stability condition.
-/

noncomputable section
open Polynomial IntermediateField
namespace Stiefel

variable {E : Type} [Field E]

/-- A maximal differential subfield keeping the distinguished element
transcendental, and containing all constants of the ambient field. -/
structure MaximalDifferentialField (D : Derivation ℤ E E) (x : E) (K : Subfield E) : Prop where
  consts : constants D ≤ K
  stable : ∀ y ∈ K, D y ∈ K
  trans : Transcendental K x
  closed : ∀ y : E, IsAlgebraic K y → y ∈ K
  maximal : ∀ S : Subfield E, K ≤ S → (∀ y ∈ S, D y ∈ S) → Transcendental S x → S ≤ K

private theorem eval_mem (K L : Subfield E) (h : K ≤ L) {y : E} (hy : y ∈ L)
    (p : K[X]) : aeval y p ∈ L := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact h a.property
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (h a.property) (pow_mem hy _)

private theorem eval_diff_mem (D : Derivation ℤ E E) (K L : Subfield E)
    (hd : ∀ a ∈ K, D a ∈ L) {y : E} (hy : y ∈ L) (p : K[X]) :
    D (aeval y p) - aeval y (derivative p) * D y ∈ L := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero, zero_mul, sub_zero]
    exact hd a a.property
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact add_mem hp hq
  | monomial n a hi =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = q at hi ⊢
    rw [derivative_mul, derivative_X, map_add (aeval y), map_mul (aeval y),
      map_mul (aeval y), map_mul (aeval y), aeval_X, map_one, D.leibniz,
      smul_eq_mul, smul_eq_mul]
    convert mul_mem hy hi using 1
    ring

variable [CharZero E]

/-- Differentiate a separable minimal polynomial. The coefficients only
need to have their derivatives in the larger field. -/
theorem deriv_mem_of_alg (D : Derivation ℤ E E) (K L : Subfield E) (h : K ≤ L)
    (hd : ∀ a ∈ K, D a ∈ L) {y : E} (hy : y ∈ L) (halg : IsAlgebraic K y) : D y ∈ L := by
  have hn := (minpoly.irreducible halg.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K y)
  have he := eval_diff_mem D K L hd hy (minpoly K y)
  rw [minpoly.aeval, map_zero, zero_sub, neg_mem_iff] at he
  have hq := div_mem he (eval_mem K L h hy (derivative (minpoly K y)))
  rwa [mul_div_cancel_left₀ _ hn] at hq

private lemma trans_const (D : Derivation ℤ E E) (x : E) (hx : D x ≠ 0) :
    Transcendental (constants D) x := by
  let d : Derivation (constants D) E E := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := fun a y ↦ by
        change D ((a : E) * y) = (a : E) * D y
        rw [D.leibniz, mem_constants.mp a.property, smul_zero, add_zero, smul_eq_mul] }
    (fun y z ↦ D.leibniz y z)
  intro halg
  have hn := (minpoly.irreducible halg.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval (constants D) x)
  have he := d.map_aeval (minpoly (constants D) x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at he
  exact hx ((mul_eq_zero.mp he.symm).resolve_left hn)

omit [CharZero E] in
private lemma trans_chain {x : E} {s : Set (Subfield E)} (hne : s.Nonempty)
    (hc : IsChain (· ≤ ·) s) (ht : ∀ K ∈ s, Transcendental K x) :
    Transcendental ↥(sSup s) x := by
  rintro ⟨p, hp, he⟩
  haveI : Nonempty s := hne.to_subtype
  have H (n : p.support) : ∃ K : s, (p.coeff n : E) ∈ K.val := by
    obtain ⟨K, hK, hm⟩ := (Subfield.mem_sSup_of_directedOn hne hc.directedOn).mp
      (p.coeff n).property
    exact ⟨⟨K, hK⟩, hm⟩
  choose j hj using H
  obtain ⟨K, hK⟩ := hc.directedOn.directed_val.finite_le j
  have hl : p.map (algebraMap ↥(sSup s) E) ∈ lifts (algebraMap K.val E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    by_cases hn : n ∈ p.support
    · exact ⟨⟨_, hK ⟨n, hn⟩ (hj ⟨n, hn⟩)⟩, rfl⟩
    · rw [notMem_support_iff.mp hn, map_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hq⟩ := hl
  change q.map (algebraMap K.val E) = _ at hq
  apply ht K.val K.property
  refine ⟨q, ?_, ?_⟩
  · intro hz
    apply Polynomial.map_ne_zero (f := algebraMap ↥(sSup s) E) hp
    rw [← hq, hz, Polynomial.map_zero]
  · rw [← eval_map_algebraMap, hq, eval_map_algebraMap]
    exact he

omit [CharZero E] in
lemma base_le (K : Subfield E) (S : IntermediateField K E) : K ≤ S.toSubfield :=
  fun a ha ↦ S.algebraMap_mem ⟨a, ha⟩

lemma closure_stable (D : Derivation ℤ E E) (K : Subfield E)
    (hd : ∀ a ∈ K, IsAlgebraic K (D a)) :
    ∀ y ∈ (algebraicClosure K E).toSubfield, D y ∈ (algebraicClosure K E).toSubfield := by
  intro y hy
  apply deriv_mem_of_alg D K _ (base_le K _) _ hy (mem_algebraicClosure_iff.mp hy)
  exact fun a ha ↦ mem_algebraicClosure_iff.mpr (hd a ha)

omit [CharZero E] in
private lemma alg_down (K : Subfield E) (x : E)
    (hx : IsAlgebraic (algebraicClosure K E).toSubfield x) : IsAlgebraic K x := by
  have h' : IsAlgebraic (algebraicClosure K E) x := hx
  exact (isIntegral_trans x h'.isIntegral).isAlgebraic

/-- Existence of a maximal differential subfield keeping `x` transcendental. -/
theorem maximalDifferentialField_exists (D : Derivation ℤ E E) (x : E) (hx : D x ≠ 0) :
    ∃ K, MaximalDifferentialField D x K := by
  let s := {K : Subfield E | (∀ y ∈ K, D y ∈ K) ∧ Transcendental K x}
  have h0 : constants D ∈ s := by
    refine ⟨?_, trans_const D x hx⟩
    intro y hy
    rw [mem_constants.mp hy]
    exact zero_mem _
  have ub : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ U ∈ s, ∀ z ∈ c, z ≤ U := by
    intro c hcs hc y hy
    have hn : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨?_, trans_chain hn hc fun K hk ↦ (hcs hk).2⟩, fun _ hz ↦ le_sSup hz⟩
    intro t ht
    obtain ⟨K, hk, hm⟩ := (Subfield.mem_sSup_of_directedOn hn hc.directedOn).mp ht
    exact le_sSup hk ((hcs hk).1 t hm)
  obtain ⟨K, hconst, hgood, hmax⟩ := zorn_le_nonempty₀ s ub _ h0
  refine ⟨K, hconst, hgood.1, hgood.2, ?_, fun S hS hd ht ↦ hmax ⟨hd, ht⟩ hS⟩
  intro y hy
  let L := (algebraicClosure K E).toSubfield
  have stable : ∀ z ∈ L, D z ∈ L := closure_stable D K fun a ha ↦
    isAlgebraic_algebraMap (⟨D a, hgood.1 a ha⟩ : K)
  have ht : Transcendental L x := fun he ↦ hgood.2 (alg_down K x he)
  have hle : L ≤ K := hmax ⟨stable, ht⟩ (base_le K _)
  exact hle (mem_algebraicClosure_iff.mpr hy)

omit [CharZero E] in
private lemma alg_incl {K L : Subfield E} (h : K ≤ L) {z : E} (hz : IsAlgebraic K z) :
    IsAlgebraic L z := by
  obtain ⟨p, hp, he⟩ := hz
  refine ⟨p.map (Subfield.inclusion h), Polynomial.map_ne_zero hp, ?_⟩
  rw [← eval_map_algebraMap, Polynomial.map_map]
  exact (eval_map_algebraMap p z).trans he

omit [CharZero E] in
private lemma swap_alg {K : Subfield E} {x y z : E} (hy : IsAlgebraic K⟮x⟯ y)
    (hz : IsAlgebraic K⟮y⟯ z) : IsAlgebraic K⟮x⟯ z := by
  let F := K⟮x⟯
  let L := F⟮y⟯
  letI : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hy.isIntegral
  have hinc : K⟮y⟯.toSubfield ≤ L.toSubfield := by
    change K⟮y⟯ ≤ L.restrictScalars K
    exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self F y))
  have h' : IsAlgebraic L z := alg_incl hinc hz
  haveI : Algebra.IsIntegral F L := Algebra.isAlgebraic_iff_isIntegral.mp
    (isAlgebraic_adjoin_simple hy.isIntegral)
  exact (isIntegral_trans (R := F) z h'.isIntegral).isAlgebraic

/-- A new element satisfying a first-order algebraic differential equation
forces the entire witness and its first derivative into a field of
transcendence degree one. -/
theorem MaximalDifferentialField.exchange {D : Derivation ℤ E E} {x : E} {K : Subfield E}
    (h : MaximalDifferentialField D x K) {y : E} (hy : y ∉ K) (hd : IsAlgebraic K⟮y⟯ (D y)) :
    IsAlgebraic K⟮x⟯ y ∧ IsAlgebraic K⟮x⟯ (D x) := by
  let F := K⟮y⟯.toSubfield
  let L := (algebraicClosure F E).toSubfield
  have hf : K ≤ F := base_le K _
  have hl : F ≤ L := base_le F _
  have hyf : y ∈ F := mem_adjoin_simple_self K y
  have hdiff : ∀ a ∈ F, D a ∈ L := by
    intro a ha
    change a ∈ K⟮y⟯ at ha
    induction ha using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact mem_algebraicClosure_iff.mpr hd
    | algebraMap z => exact hl (hf (h.stable z z.property))
    | add a b _ _ hi hj => rw [map_add]; exact add_mem hi hj
    | inv a ha hi =>
      rw [D.leibniz_inv, smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem (inv_mem (hl ha)) _)) hi
    | mul a b ha hb hi hj =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hl ha) hj) (mul_mem (hl hb) hi)
  have hstable : ∀ a ∈ L, D a ∈ L := closure_stable D F fun a ha ↦
    mem_algebraicClosure_iff.mp (hdiff a ha)
  have ax : IsAlgebraic F x := by
    by_contra hn
    have ht : Transcendental L x := fun he ↦ hn (alg_down F x he)
    exact hy (h.maximal L (hf.trans hl) hstable ht (hl hyf))
  have ty : Transcendental K y := fun he ↦ hy (h.closed y he)
  have ay : IsAlgebraic K⟮x⟯ y := IntermediateField.isAlgebraic_adjoin_iff.mpr
    (.adjoin_singleton ty h.trans (IntermediateField.isAlgebraic_adjoin_iff.mp ax))
  have adx : IsAlgebraic F (D x) := mem_algebraicClosure_iff.mp
    (hstable x (mem_algebraicClosure_iff.mpr ax))
  exact ⟨ay, swap_alg ay adx⟩

end Stiefel
