import Stiefel.PainleveConjDeriv
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Descent to a rational function of the two generators

Every conjugate of the phase coordinate x over K(u,v) satisfies a logarithmic
relation in the relative algebraic closure. Differential rigidity makes each
conjugate algebraic over K(x). The coefficients of the minimal polynomial
are therefore algebraic over K(x) as well. At least one of them must be
transcendental over K, since x is.
-/

noncomputable section

namespace Stiefel
open IntermediateField Polynomial Differential
variable {E : Type} [Field E] {D : Derivation ℤ E E} {K L : Subfield E}

namespace PainleveConj

@[implicit_reducible] private def subDiff (D : Derivation ℤ E E) (S : Subfield E)
    (hs : ∀ y ∈ S, D y ∈ S) : Differential S where
  deriv := Derivation.mk'
    { toFun := fun y ↦ ⟨D y.val, hs _ y.property⟩
      map_add' := fun y z ↦ Subtype.ext (map_add D y.val z.val)
      map_smul' := fun r y ↦ Subtype.ext (map_smul D.toLinearMap r y.val) }
    (fun y z ↦ Subtype.ext (D.leibniz y.val z.val))

/-- A polynomial which splits over a subfield has all coefficients in it. -/
private lemma split_coeffs (S : Subfield E) {q : E[X]} (hm : q.Monic) (hs : q.Splits)
    (hr : ∀ z ∈ q.roots, z ∈ S) (n : ℕ) : q.coeff n ∈ S := by
  have lift : q ∈ lifts (algebraMap S E) := by
    rw [hs.eq_prod_roots_of_monic hm]
    apply Subsemiring.multiset_prod_mem
    intro f hf
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hf
    rw [sub_eq_add_neg, ← map_neg]
    exact add_mem (X_mem_lifts _) (C'_mem_lifts ⟨⟨-z, neg_mem (hr z hz)⟩, rfl⟩)
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts q).mp lift n
  rw [← ha]
  exact a.property

/-- A transcendental element cannot be a root of a nonzero polynomial with
all coefficients in the ground field. -/
private lemma trans_coeff {x : E} (hx : Transcendental K x) {q : E[X]}
    (hne : q ≠ 0) (he : q.eval x = 0) : ∃ n : ℕ, q.coeff n ∉ K := by
  by_contra! ha
  have lift : q ∈ lifts (algebraMap K E) :=
    (lifts_iff_coeff_lifts q).mpr fun n ↦ ⟨⟨_, ha n⟩, rfl⟩
  obtain ⟨r, hr⟩ := (mem_lifts q).mp lift
  apply hx
  refine ⟨r, ?_, ?_⟩
  · intro hz
    exact hne (hr.symm.trans (by rw [hz, Polynomial.map_zero]))
  · rw [← eval_map_algebraMap, hr, he]

variable [CharZero E] [IsAlgClosed E]

/-- An embedding realizing any given conjugate preserves the logarithmic
relation and fixes its curve parameter. -/
private lemma image_relation (p : Phase D) (hs : ∀ y ∈ L, D y ∈ L)
    (hx : IsAlgebraic L p.x) (ha : p.a ∈ acl L) (hc : p.c ∈ L)
    {z : E} (hz : aeval z (minpoly L p.x) = 0) :
    ∃ a f : E, a ∈ acl L ∧ z ∈ acl L ∧ D a = D z / z ∧
      f ≠ 0 ∧ f + f⁻¹ = p.c * (z + z⁻¹) := by
  let M := algebraicClosure L E
  have stable : ∀ y ∈ M.toSubfield, D y ∈ M.toSubfield :=
    closure_stable D L fun y hy ↦ algebraic_of_mem (hs y hy)
  letI : Differential E := ⟨D⟩
  letI : Differential L := subDiff D L hs
  letI : Differential M := subDiff D M.toSubfield stable
  letI : DifferentialAlgebra L E := ⟨fun _ ↦ rfl⟩
  letI : DifferentialAlgebra L M := ⟨fun _ ↦ rfl⟩
  let X₀ : M := ⟨p.x, mem_acl.mpr hx⟩
  let A : M := ⟨p.a, ha⟩
  let F : M := ⟨p.f, (curve_mem p (into L hc) (mem_acl.mpr hx)).1⟩
  let c : L := ⟨p.c, hc⟩
  have hm : minpoly L p.x = minpoly L X₀ := minpoly.algHom_eq M.val M.val.injective X₀
  rw [hm] at hz
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun y : M ↦ ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩) hz
  have alg (y : M) : σ y ∈ acl L :=
    mem_acl.mpr ((Algebra.IsIntegral.isIntegral (R := L) y).map σ).isAlgebraic
  have logrel : A′ = X₀′ / X₀ := Subtype.ext p.logx
  have curve : F + F⁻¹ = algebraMap L M c * (X₀ + X₀⁻¹) := Subtype.ext p.curve
  have fn : F ≠ 0 := fun e ↦ p.f_ne (congrArg Subtype.val e)
  rw [← hσ]
  refine ⟨σ A, σ F, alg A, alg X₀, ?_, fun h ↦
    fn (σ.injective (h.trans (map_zero σ).symm)), ?_⟩
  · change (σ A)′ = (σ X₀)′ / σ X₀
    rw [← Differential.algHom_deriv' σ σ.injective,
      ← Differential.algHom_deriv' σ σ.injective, logrel, map_div₀]
  · have hcurve := congrArg σ curve
    rw [map_add, map_inv₀, map_mul, σ.commutes, map_add, map_inv₀] at hcurve
    exact hcurve

end PainleveConj

open PainleveConj
namespace Phase

/-- Every coefficient of the minimal polynomial of x over the differential
field K(u,v) is algebraic over K(x), and at least one gives a transcendental
element of K(u,v) algebraic over K(x). -/
theorem painleve_coefficients [CharZero E] [IsAlgClosed E] (p : Phase D)
    (h : MaximalDifferentialField D p.x K) (u v : E)
    (hs : ∀ y ∈ K⟮u,v⟯, D y ∈ K⟮u,v⟯) (hx : IsAlgebraic K⟮u,v⟯ p.x) :
    (∀ n : ℕ, IsAlgebraic K⟮p.x⟯ (((minpoly K⟮u,v⟯ p.x).coeff n : K⟮u,v⟯) : E)) ∧
    ∃ w ∈ K⟮u,v⟯, Transcendental K w ∧ IsAlgebraic K⟮p.x⟯ w := by
  let L := K⟮u,v⟯.toSubfield
  let q := (minpoly L p.x).map (algebraMap L E)
  have hx' : IsAlgebraic L p.x := hx
  have hm : q.Monic := (minpoly.monic hx'.isIntegral).map _
  have hl : K ≤ L := base_le K _
  have ha := (logs_mem p h hl hs hx').1
  have hr (z : E) (hz : z ∈ q.roots) : z ∈ plus K p.x := by
    have he : aeval z (minpoly L p.x) = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots hm.ne_zero).mp hz
    obtain ⟨a, f, hA, hZ, hd, hf, hc⟩ := image_relation p hs hx' ha (hl (h.consts p.dc)) he
    exact mem_acl.mpr (conjugate_alg p h hs hx hA hZ hd hf hc)
  have coeff (n : ℕ) : IsAlgebraic K⟮p.x⟯ (q.coeff n) :=
    mem_acl.mp (split_coeffs _ hm (IsAlgClosed.splits q) hr n)
  refine ⟨?_, ?_⟩
  · intro n
    have hn := coeff n
    unfold q at hn
    rw [coeff_map] at hn
    exact hn
  · have he : q.eval p.x = 0 := by unfold q; rw [eval_map_algebraMap, minpoly.aeval]
    obtain ⟨n, hn⟩ := trans_coeff h.trans hm.ne_zero he
    refine ⟨q.coeff n, ?_, fun e ↦ hn (h.closed _ e), coeff n⟩
    unfold q
    rw [coeff_map]
    exact ((minpoly L p.x).coeff n).property

end Phase
end Stiefel
