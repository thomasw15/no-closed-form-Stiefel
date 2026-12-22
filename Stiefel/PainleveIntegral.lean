import Stiefel.PainleveAdic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Bounding differentiation on the integral closure

At a prime over T = 0, a finite module generating set bounds differentiation
on the integral closure and then on its localization. Because the coefficient
field is algebraically closed we can subtract the residue of the generator
with largest derivative. The resulting element has strictly positive order.
-/

noncomputable section
open Polynomial IsDedekindDomain WithZero
namespace Stiefel.Painleve.Adic

variable {k B F : Type} [Field k] [CommRing B] [Field F]

private lemma lift_residue [IsAlgClosed k] [Algebra k[X] B] [Algebra.IsIntegral k[X] B]
    (I : Ideal B) [I.IsPrime] (hX : algebraMap k[X] B X ∈ I) (b : B) :
    ∃ a : k, b - algebraMap k[X] B (C a) ∈ I := by
  let f := Ideal.Quotient.mk I
  let j := (f.comp (algebraMap k[X] B)).comp C
  have he : j.comp (evalRingHom 0) = f.comp (algebraMap k[X] B) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, coe_evalRingHom, eval_C]
      rfl
    · simp only [RingHom.comp_apply, coe_evalRingHom, eval_X, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hX).symm
  obtain ⟨p, hp, hz⟩ := Algebra.IsIntegral.isIntegral (R := k[X]) b
  have hr : (map j (p.map (evalRingHom 0))).IsRoot (f b) := by
    rw [IsRoot.def, eval_map, eval₂_map, he, ← hom_eval₂, hz, map_zero]
  obtain ⟨a, ha⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot
    (hp.map (evalRingHom 0)).ne_zero hr
  refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, sub_eq_zero]
  exact ha.symm

variable (V : Valuation F ℤᵐ⁰) (D : Derivation ℤ F F)

/-- Bounds on the derivatives of a finite generating set propagate under
addition, multiplication and division by units. -/
private def bound (M : ℤᵐ⁰) (x : F) := V (D x) ≤ M

private lemma bound_add {M : ℤᵐ⁰} {x y : F} (hx : bound V D M x) (hy : bound V D M y) :
    bound V D M (x+y) := by
  unfold bound
  rw [map_add]
  exact (V.map_add ..).trans (max_le hx hy)

private lemma bound_mul {M : ℤᵐ⁰} {x y : F} (hx : bound V D M x) (hy : bound V D M y)
    (h1 : V x ≤ 1) (h2 : V y ≤ 1) : bound V D M (x*y) := by
  unfold bound
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  apply (V.map_add ..).trans
  rw [map_mul, map_mul]
  exact max_le ((mul_le_of_le_one_left' h1).trans hy) ((mul_le_of_le_one_left' h2).trans hx)

private lemma bound_inv {M : ℤᵐ⁰} {x : F} (hx : bound V D M x) (h : V x = 1) :
    bound V D M x⁻¹ := by
  unfold bound
  rw [D.leibniz_inv, smul_eq_mul, map_mul, V.map_neg, map_pow, map_inv₀, h, inv_one,
    one_pow, one_mul]
  exact hx

private lemma bound_poly [Algebra k[X] F] (M : ℤᵐ⁰)
    (hi : ∀ x : k[X], V (algebraMap k[X] F x) ≤ 1)
    (hc : ∀ a : k, bound V D M (algebraMap k[X] F (C a)))
    (ht : bound V D M (algebraMap k[X] F X)) :
    ∀ p : k[X], bound V D M (algebraMap k[X] F p) := by
  intro p
  induction p using Polynomial.induction_on with
  | C a => exact hc a
  | add p q hp hq => rw [map_add]; exact bound_add V D hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul]
    exact bound_mul V D ih ht (hi _) (hi _)

variable [IsDedekindDomain B] [Algebra B F] [IsFractionRing B F]

private lemma bound_loc (q : HeightOneSpectrum B) (M : ℤᵐ⁰)
    (hb : ∀ b : B, bound (q.valuation F) D M (algebraMap B F b)) (x : F)
    (hx : q.valuation F x ≤ 1) : bound (q.valuation F) D M x := by
  change x ∈ (q.valuation F).valuationSubring at hx
  rw [← q.valuationSubringAtPrime_eq_valuationSubring] at hx
  obtain ⟨a, b, hb', rfl⟩ := hx
  have h1 : q.valuation F (algebraMap B F b) = 1 := by
    rw [q.valuation_of_algebraMap, q.intValuation_eq_one_iff_mem_primeCompl]
    exact hb'
  apply bound_mul _ D (hb a) (bound_inv _ D (hb b) h1)
  · rw [q.valuation_of_algebraMap]; exact q.intValuation_le_one _
  · rw [map_inv₀, h1, inv_one]

private lemma bound_span [Algebra k[X] B] [Algebra k[X] F] [IsScalarTower k[X] B F]
    (q : HeightOneSpectrum B) (M : ℤᵐ⁰)
    (hp : ∀ p : k[X], bound (q.valuation F) D M (algebraMap k[X] F p))
    (s : Finset B) (hs : Submodule.span k[X] (s : Set B) = ⊤)
    (h : ∀ b ∈ s, bound (q.valuation F) D M (algebraMap B F b)) :
    ∀ b : B, bound (q.valuation F) D M (algebraMap B F b) := by
  have h1 (x : B) : q.valuation F (algebraMap B F x) ≤ 1 := by
    rw [q.valuation_of_algebraMap]; exact q.intValuation_le_one _
  intro b
  have hm : b ∈ Submodule.span k[X] (s : Set B) := by rw [hs]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [bound]
  | add x y _ _ hx hy => rw [map_add]; exact bound_add _ D hx hy
  | smul p x _ hx =>
    rw [Algebra.smul_def, map_mul]
    apply bound_mul _ D _ hx (h1 _) (h1 _)
    rw [← IsScalarTower.algebraMap_apply]
    exact hp p

theorem small_max [IsAlgClosed k] [Algebra k[X] B] [Algebra k[X] F] [IsScalarTower k[X] B F]
    [Module.Finite k[X] B] [Algebra.IsIntegral k[X] B]
    (q : HeightOneSpectrum B) (hX : algebraMap k[X] B X ∈ q.asIdeal)
    (m l : ℤᵐ⁰) (hl : m < l)
    (hc : ∀ a : k, q.valuation F (D (algebraMap k[X] F (C a))) ≤ m)
    (ht : q.valuation F (D (algebraMap k[X] F X)) ≤ m) :
    ∃ a : F, q.valuation F a < 1 ∧ ∀ y, q.valuation F y ≤ 1 →
      q.valuation F (D y) < l ∨ q.valuation F (D y) ≤ q.valuation F (D a) := by
  classical
  let W := q.valuation F
  let i := algebraMap B F
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[X]) (M := B)
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (insert 0 s) (fun b => W (D (i b)))
    (Finset.insert_nonempty ..)
  obtain ⟨a, ha⟩ := lift_residue q.asIdeal hX b
  let r := algebraMap k[X] B (C a)
  refine ⟨i (b-r), ?_, ?_⟩
  · rw [show i = algebraMap B F from rfl, q.valuation_of_algebraMap, q.intValuation_lt_one_iff_mem]
    exact ha
  let M := max m (W (D (i b)))
  have hi (x : k[X]) : W (algebraMap k[X] F x) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply k[X] B F, show W = q.valuation F from rfl,
      q.valuation_of_algebraMap]
    exact q.intValuation_le_one _
  have hpoly := bound_poly W D M hi (fun a => (hc a).trans (le_max_left ..))
    (ht.trans (le_max_left ..))
  have ha' := bound_span D q M hpoly s hs (fun c h => (hb _ (Finset.mem_insert_of_mem h)).trans
    (le_max_right ..))
  intro y hy
  have h : W (D y) ≤ max m (W (D (i b))) := bound_loc D q M ha' y hy
  have hr : W (D (i r)) ≤ m := by
    change W (D (algebraMap B F (algebraMap k[X] B (C a)))) ≤ m
    rw [← IsScalarTower.algebraMap_apply]
    exact hc a
  have e : D (i b) = D (i (b-r)) + D (i r) := by rw [map_sub, map_sub, sub_add_cancel]
  rw [e] at h
  rcases le_max_iff.mp h with h|h
  · exact .inl (h.trans_lt hl)
  rcases le_max_iff.mp (h.trans (W.map_add ..)) with h|h
  · exact .inr h
  · exact .inl ((h.trans hr).trans_lt hl)

end Stiefel.Painleve.Adic
