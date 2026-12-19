import Mathlib.FieldTheory.Differential.Liouville
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Logarithmic differentials on the curve of Lemma 3.2

We use a norm argument in place of the two Puiseux expansions. If an algebraic
primitive `h` were nonconstant, take `h` as the independent variable. Norms
in a finite normal closure would express a nonzero constant as a sum of
rational logarithmic derivatives in `h`. Every such derivative vanishes at
infinity. The defining equation of the curve then gives linear independence.
-/

noncomputable section
open IntermediateField Polynomial Differential

namespace Stiefel
namespace Residue

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Rational functions vanishing at infinity, evaluated at `h`. -/
private def Proper (K : Type*) [Field K] [Algebra K E] (h z : E) : Prop :=
  ∃ p q : K[X], q ≠ 0 ∧ p.degree < q.degree ∧ z = aeval h p / aeval h q

variable {h y z : E}

private lemma eval_ne (ht : Transcendental K h) {p : K[X]} (hp : p ≠ 0) :
    aeval h p ≠ 0 := fun he ↦ ht ⟨p, hp, he⟩

private lemma Proper.add (ht : Transcendental K h)
    (hy : Proper K h y) (hz : Proper K h z) : Proper K h (y + z) := by
  obtain ⟨p, q, hq, hpq, rfl⟩ := hy
  obtain ⟨r, s, hs, hrs, rfl⟩ := hz
  refine ⟨p * s + q * r, q * s, mul_ne_zero hq hs, ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_add_le ..)
    simp only [degree_mul]
    exact max_lt (WithBot.add_lt_add_right (degree_ne_bot.mpr hs) hpq)
      (WithBot.add_lt_add_left (degree_ne_bot.mpr hq) hrs)
  · rw [map_add, map_mul, map_mul, map_mul]
    field_simp [eval_ne ht hq, eval_ne ht hs]

private lemma Proper.const_mul (hy : Proper K h y) (a : K) :
    Proper K h (algebraMap K E a * y) := by
  obtain ⟨p, q, hq, hpq, rfl⟩ := hy
  refine ⟨C a * p, q, hq, ?_, ?_⟩
  · rw [degree_mul]
    have hl : (C a).degree + p.degree ≤ 0 + p.degree := add_le_add_left degree_C_le _
    exact lt_of_le_of_lt (by simpa using hl) hpq
  · rw [map_mul, aeval_C, mul_div_assoc]

private lemma Proper.not_const (ht : Transcendental K h) {a : K} (ha : a ≠ 0)
    (hy : Proper K h (algebraMap K E a)) : False := by
  obtain ⟨p, q, hq, hpq, he⟩ := hy
  have ep : C a * q = p := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul, aeval_C]
    exact (eq_div_iff (eval_ne ht hq)).mp he
  rw [← ep, degree_C_mul ha] at hpq
  exact lt_irrefl _ hpq

private lemma proper_log (D : Derivation K E E) (ht : Transcendental K h)
    (hd : D h = 1) (hy : y ∈ K⟮h⟯) (hne : y ≠ 0) : Proper K h (D y / y) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K _).mp hy
  have hp : aeval h p ≠ 0 := fun e ↦ hne (by simp [e])
  have hq : aeval h q ≠ 0 := fun e ↦ hne (by simp [e])
  have pp : p ≠ 0 := fun e ↦ hp (by simp [e])
  have qq : q ≠ 0 := fun e ↦ hq (by simp [e])
  have sp : Proper K h (aeval h (derivative p) / aeval h p) :=
    ⟨_, _, pp, degree_derivative_lt pp, rfl⟩
  have sq : Proper K h (aeval h (derivative q) / aeval h q) :=
    ⟨_, _, qq, degree_derivative_lt qq, rfl⟩
  convert sp.add ht (sq.const_mul (-1)) using 1
  rw [D.leibniz_div, D.map_aeval, D.map_aeval, hd, map_neg, map_one]
  simp only [smul_eq_mul]
  field_simp
  ring

section Norm

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero F]
  [Differential F] [Differential L] [DifferentialAlgebra F L]

private lemma aut_log_norm [FiniteDimensional F L] [IsGalois F L] (x : L) (hx : x ≠ 0) :
    algebraMap F L (logDeriv (Algebra.norm F x)) =
      ∑ σ : L ≃ₐ[F] L, σ (logDeriv x) := by
  rw [← logDeriv_algebraMap, Algebra.norm_eq_prod_automorphisms, logDeriv_prod]
  · exact Finset.sum_congr rfl fun σ _ ↦ by
      simp only [logDeriv, map_div₀, algEquiv_deriv']
  · exact fun σ _ ↦ (map_ne_zero_iff σ σ.injective).mpr hx

private lemma sum_norm [FiniteDimensional F L] [IsGalois F L] (a b : F) (x f : L)
    (hx : x ≠ 0) (hf : f ≠ 0)
    (he : 1 = algebraMap F L a * logDeriv x + algebraMap F L b * logDeriv f) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u v : F, u ≠ 0 ∧ v ≠ 0 ∧
      (n : F) = a * logDeriv u + b * logDeriv v := by
  refine ⟨Fintype.card (L ≃ₐ[F] L), Fintype.card_ne_zero, Algebra.norm F x, Algebra.norm F f,
    Algebra.norm_ne_zero_iff.mpr hx, Algebra.norm_ne_zero_iff.mpr hf, ?_⟩
  apply (algebraMap F L).injective
  rw [map_natCast, map_add, map_mul, map_mul, aut_log_norm x hx, aut_log_norm f hf,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _σ : L ≃ₐ[F] L, (1 : L) := by simp
    _ = _ := Finset.sum_congr rfl fun σ _ ↦ by simpa using congrArg σ he

private lemma finite_norm [FiniteDimensional F L] (a b : F) (x f : L)
    (hx : x ≠ 0) (hf : f ≠ 0)
    (he : 1 = algebraMap F L a * logDeriv x + algebraMap F L b * logDeriv f) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u v : F, u ≠ 0 ∧ v ≠ 0 ∧
      (n : F) = a * logDeriv u + b * logDeriv v := by
  let N := normalClosure F L (AlgebraicClosure F)
  let i : L →ₐ[F] N := (normalClosure.algHomEquiv F L _).symm IsAlgClosed.lift
  apply sum_norm a b (i x) (i f) ((map_ne_zero_iff i i.injective).mpr hx)
    ((map_ne_zero_iff i i.injective).mpr hf)
  simpa only [map_one, map_add, map_mul, AlgHom.commutes, logDeriv, map_div₀,
    algHom_deriv' i i.injective] using congrArg i he

end Norm

private lemma stable (D : Derivation K E E) (hd : D h = 1)
    (hy : y ∈ K⟮h⟯) : D y ∈ K⟮h⟯ := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [hd]
    exact one_mem _
  | algebraMap x => simp
  | add x y _ _ hi hj => rw [map_add]; exact add_mem hi hj
  | inv x hx hi =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) _)) hi
  | mul x y hx hy hi hj =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx hj) (mul_mem hy hi)

@[implicit_reducible] private def baseDiff (D : Derivation K E E) (hd : D h = 1) : Differential K⟮h⟯ where
  deriv := Derivation.mk'
    { toFun := fun y ↦ ⟨D y.val, stable D hd y.property⟩
      map_add' := fun y z ↦ Subtype.ext (map_add D y.val z.val)
      map_smul' := fun r y ↦ Subtype.ext (map_smul (D.restrictScalars ℤ).toLinearMap r y.val) }
    (fun y z ↦ Subtype.ext (D.leibniz y.val z.val))

variable [CharZero K] [CharZero E]

private lemma no_primitive (D : Derivation K E E) (ht : Transcendental K h)
    (hd : D h = 1) (a b : K) (x f : E) (hx : x ≠ 0) (hf : f ≠ 0)
    (ax : IsAlgebraic K⟮h⟯ x) (af : IsAlgebraic K⟮h⟯ f)
    (he : 1 = algebraMap K E a * (D x / x) + algebraMap K E b * (D f / f)) : False := by
  let F := K⟮h⟯
  letI : Differential E := ⟨D.restrictScalars ℤ⟩
  letI : Differential F := baseDiff D hd
  letI : DifferentialAlgebra F E := ⟨fun _ ↦ rfl⟩
  let L := F⟮x, f⟯
  letI : FiniteDimensional F L := finiteDimensional_adjoin_pair ax.isIntegral af.isIntegral
  let X : L := ⟨x, mem_adjoin_pair_left F x f⟩
  let Y : L := ⟨f, mem_adjoin_pair_right F x f⟩
  have hX : X ≠ 0 := fun e ↦ hx (congrArg Subtype.val e)
  have hY : Y ≠ 0 := fun e ↦ hf (congrArg Subtype.val e)
  have eh : 1 = algebraMap F L (algebraMap K F a) * logDeriv X +
      algebraMap F L (algebraMap K F b) * logDeriv Y := by
    apply (algebraMap L E).injective
    rw [map_one, map_add, map_mul, map_mul, ← logDeriv_algebraMap,
      ← logDeriv_algebraMap, ← IsScalarTower.algebraMap_apply F L E,
      ← IsScalarTower.algebraMap_apply F L E, ← IsScalarTower.algebraMap_apply K F E,
      ← IsScalarTower.algebraMap_apply K F E]
    exact he
  obtain ⟨n, hn, u, v, hu, hv, en⟩ :=
    finite_norm (algebraMap K F a) (algebraMap K F b) X Y hX hY eh
  have hu' : (u : E) ≠ 0 := fun e ↦ hu (Subtype.ext e)
  have hv' : (v : E) ≠ 0 := fun e ↦ hv (Subtype.ext e)
  have ep : algebraMap K E (n : K) = algebraMap K E a * (D u.val / u.val) +
      algebraMap K E b * (D v.val / v.val) := by
    rw [map_natCast]
    have e := congrArg (algebraMap F E) en
    rw [map_natCast, map_add, map_mul, map_mul, ← logDeriv_algebraMap, ← logDeriv_algebraMap,
      ← IsScalarTower.algebraMap_apply K F E, ← IsScalarTower.algebraMap_apply K F E] at e
    exact e
  apply Proper.not_const ht (Nat.cast_ne_zero.mpr hn)
  rw [ep]
  exact ((proper_log D ht hd u.property hu').const_mul a).add ht
    ((proper_log D ht hd v.property hv').const_mul b)

omit [CharZero E] in
private lemma zero_of_algebraic (D : Derivation K E E) (ha : IsAlgebraic K h) : D h = 0 := by
  have hn := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K h)
  have he := D.map_aeval (minpoly K h) h
  rw [minpoly.aeval, map_zero, smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn

omit [CharZero E] in
private lemma quadratic {F : Type*} [Field F] [Algebra F E] (t : F) (f : E) (hf : f ≠ 0)
    (he : f + f⁻¹ = algebraMap F E t) : IsAlgebraic F f := by
  refine ⟨X ^ 2 - C t * X + 1, ?_, ?_⟩
  · intro hq
    have hh := congrArg (eval 0) hq
    simp at hh
  · simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one, ← he]
    field_simp
    ring

omit [CharZero E] [CharZero K] in
private lemma companion_alg (x f : E) (c : K) (hf : f ≠ 0)
    (he : f + f⁻¹ = algebraMap K E c * (x + x⁻¹)) (ax : IsAlgebraic K⟮h⟯ x) :
    IsAlgebraic K⟮h⟯ f := by
  let F := K⟮h⟯
  let L := F⟮x⟯
  letI : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional ax.isIntegral
  let X : L := ⟨x, mem_adjoin_simple_self F x⟩
  let t : L := algebraMap F L (algebraMap K F c) * (X + X⁻¹)
  have et : f + f⁻¹ = algebraMap L E t := by
    unfold t
    rw [map_mul, map_add, map_inv₀, ← IsScalarTower.algebraMap_apply F L E,
      ← IsScalarTower.algebraMap_apply K F E]
    exact he
  exact (isIntegral_trans f (quadratic t f hf et).isIntegral).isAlgebraic

private lemma exact_zero (D : Derivation K E E) (x f h : E) (hx : Transcendental K x)
    (hf : f ≠ 0) (c a b : K) (heq : f + f⁻¹ = algebraMap K E c * (x + x⁻¹))
    (halg : IsAlgebraic K⟮x⟯ h)
    (hder : D h = algebraMap K E a * (D x / x) + algebraMap K E b * (D f / f)) :
    D h = 0 := by
  by_contra hd
  have ht : Transcendental K h := fun ha ↦ hd (zero_of_algebraic D ha)
  have ax : IsAlgebraic K⟮h⟯ x := by
    have e := IsAlgebraic.adjoin_singleton hx ht
      (IntermediateField.isAlgebraic_adjoin_iff.mp halg)
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr e
  let d := (D h)⁻¹ • D
  have dh : d h = 1 := inv_mul_cancel₀ hd
  have xn : x ≠ 0 := fun e ↦ hx (by rw [e]; exact isAlgebraic_zero)
  apply no_primitive d ht dh a b x f xn hf ax (companion_alg x f c hf heq ax)
  change 1 = _ * ((D h)⁻¹ * D x / x) + _ * ((D h)⁻¹ * D f / f)
  calc
    1 = (D h)⁻¹ * D h := (inv_mul_cancel₀ hd).symm
    _ = _ := by rw [hder]; ring

omit [CharZero K] [CharZero E] in
private lemma diff_sum (D : Derivation K E E) (y : E) (hy : y ≠ 0) :
    D (y + y⁻¹) = (y - y⁻¹) * (D y / y) := by
  rw [map_add, D.leibniz_inv, smul_eq_mul]
  field_simp
  ring

omit [CharZero K] [CharZero E] in
private lemma linear_relation (D : Derivation K E E) (x f : E)
    (hx : x ≠ 0) (hd : D x ≠ 0) (hf : f ≠ 0) (c a b : K)
    (heq : f + f⁻¹ = algebraMap K E c * (x + x⁻¹))
    (hder : 0 = algebraMap K E a * (D x / x) + algebraMap K E b * (D f / f)) :
    algebraMap K E a * (f - f⁻¹) + algebraMap K E b * algebraMap K E c * (x - x⁻¹) = 0 := by
  have e := congrArg D heq
  rw [diff_sum D f hf, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
    diff_sum D x hx] at e
  apply mul_right_cancel₀ (div_ne_zero hd hx)
  linear_combination -(f - f⁻¹) * hder - algebraMap K E b * e

omit [CharZero E] in
private lemma independent (x f : E) (hx : Transcendental K x) (hf : f ≠ 0)
    (c a b : K) (hc : c ≠ 0) (hc1 : c ^ 2 ≠ 1)
    (heq : f + f⁻¹ = algebraMap K E c * (x + x⁻¹))
    (hlin : algebraMap K E a * (f - f⁻¹) +
      algebraMap K E b * algebraMap K E c * (x - x⁻¹) = 0) : a = 0 ∧ b = 0 := by
  have xn : x ≠ 0 := fun e ↦ hx (by rw [e]; exact isAlgebraic_zero)
  let p : K[X] := C a ^ 2 * (C c ^ 2 * (X ^ 2 + 1) ^ 2 - 4 * X ^ 2) -
    C b ^ 2 * C c ^ 2 * (X ^ 2 - 1) ^ 2
  have hs : (f - f⁻¹) ^ 2 = (algebraMap K E c * (x + x⁻¹)) ^ 2 - 4 := by
    rw [← heq]
    field_simp
    ring
  have hs' := congrArg (fun t ↦ t ^ 2) (eq_neg_of_add_eq_zero_left hlin)
  simp only [mul_pow, neg_sq, hs] at hs'
  have ep : p = 0 := by
    apply transcendental_iff_injective.mp hx
    simp only [p, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one,
      map_ofNat, map_zero]
    field_simp at hs'
    linear_combination hs'
  have h1 := congrArg (eval 1) ep
  simp only [p, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eval_ofNat, eval_zero] at h1
  have ha : a = 0 := by
    by_contra hn
    apply mul_ne_zero (mul_ne_zero (show (4 : K) ≠ 0 by norm_num) (pow_ne_zero 2 hn))
      (sub_ne_zero.mpr hc1)
    linear_combination h1
  have h0 := congrArg (eval 0) ep
  simp [p, ha, hc] at h0
  exact ⟨ha, h0⟩

end Residue

/-- The algebraic-primitive obstruction in Lemma 3.2. A nonzero constant linear
combination of the two logarithmic differentials cannot be exact in an
algebraic extension of the function field. -/
theorem residue_obstruction {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero K] [CharZero E] (D : Derivation K E E) (x f h : E)
    (hx : Transcendental K x) (hd : D x ≠ 0) (hf : f ≠ 0)
    (c a b : K) (hc : c ≠ 0) (hc1 : c ^ 2 ≠ 1)
    (heq : f + f⁻¹ = algebraMap K E c * (x + x⁻¹))
    (halg : IsAlgebraic K⟮x⟯ h)
    (hder : D h = algebraMap K E a * (D x / x) + algebraMap K E b * (D f / f)) :
    a = 0 ∧ b = 0 := by
  have hz := Residue.exact_zero D x f h hx hf c a b heq halg hder
  rw [hz] at hder
  have xn : x ≠ 0 := fun e ↦ hx (by rw [e]; exact isAlgebraic_zero)
  exact Residue.independent x f hx hf c a b hc hc1 heq
    (Residue.linear_relation D x f xn hd hf c a b heq hder)

end Stiefel
