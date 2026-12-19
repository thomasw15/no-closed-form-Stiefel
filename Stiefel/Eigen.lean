import Stiefel.Constants
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.Separable

/-!
# Rigidity on a finite-dimensional space of solutions

A commuting derivation cannot act nontrivially on such a space when the base
contains every primitive and exponential of a primitive over itself.  The key
is to take an eigenvector in the *image* of the derivation.  This also handles
the case of a nonzero nilpotent endomorphism.
-/

noncomputable section
namespace Stiefel

open Polynomial

variable {E : Type*} [Field E]

private def overSubfield (δ : Derivation ℤ E E) (F : Subfield E)
    (h : ∀ x ∈ F, δ x = 0) : Derivation F E E where
  toFun := δ
  map_add' := map_add δ
  map_smul' a x := by
    change δ ((a : E) * x) = (a : E) * δ x
    rw [δ.leibniz, h a a.property, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

/-- Constants are algebraically closed when the ambient field is algebraically
closed of characteristic zero. Differentiate an irreducible equation over them. -/
theorem isAlgClosed_constants [CharZero E] [IsAlgClosed E] (D : Derivation ℤ E E) :
    IsAlgClosed (constants D) := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero E p hp.degree_pos.ne'
  let d := overSubfield D (constants D) fun _ h => h
  have hd := d.map_aeval p x
  rw [hx, map_zero, smul_eq_mul] at hd
  have hdx : D x = 0 := (mul_eq_zero.mp hd.symm).resolve_left
    (hp.separable.aeval_derivative_ne_zero hx)
  exact ⟨⟨x, hdx⟩, isRoot_of_aeval_algebraMap_eq_zero (S := E) hx⟩

private theorem no_image_eigenvector (D δ : Derivation ℤ E E) (K S : Subfield E)
    (hDS : ∀ y ∈ S, D y ∈ S) (hδ : ∀ y ∈ K, δ y = 0)
    (hker : ∀ y ∈ S, δ y = 0 → y ∈ K)
    (hcomm : ∀ y ∈ S, D (δ y) = δ (D y))
    (hprim : ∀ y : E, D y ∈ K → y ∈ K)
    (hexp : ∀ y : E, D y / y ∈ K → y ∈ K)
    {w v μ : E} (hw : w ∈ S) (hv : v ∈ S) (hwv : δ w = v) (hvne : v ≠ 0)
    (hμ : D μ = 0) (he : δ v = μ * v) : False := by
  have hlog : δ (D v / v) = 0 := by
    rw [δ.leibniz_div, ← hcomm v hv, he, D.leibniz, hμ]
    simp only [smul_eq_mul]
    ring
  have hvK := hexp v (hker _ (S.div_mem (hDS v hv) hv) hlog)
  have heq : δ (w / v) = 1 := by
    rw [δ.leibniz_div_const _ _ (hδ v hvK), hwv, smul_eq_mul, inv_mul_cancel₀ hvne]
  have hwvS := S.div_mem hw hv
  have hD : δ (D (w / v)) = 0 := by
    rw [← hcomm _ hwvS, heq, D.map_one_eq_zero]
  have hwvK := hprim (w / v) (hker _ (hDS _ hwvS) hD)
  exact one_ne_zero (heq.symm.trans (hδ _ hwvK))

/-- A commuting derivation annihilates every finite-dimensional stable space
over the field of constants, under the stated descent hypotheses. -/
theorem eigen_rigidity [CharZero E] [IsAlgClosed E] (D δ : Derivation ℤ E E)
    (K S : Subfield E) (hC : constants D ≤ K) (_hKS : K ≤ S)
    (hDS : ∀ y ∈ S, D y ∈ S) (hδ : ∀ y ∈ K, δ y = 0)
    (hker : ∀ y ∈ S, δ y = 0 → y ∈ K)
    (hcomm : ∀ y ∈ S, D (δ y) = δ (D y))
    (hprim : ∀ y : E, D y ∈ K → y ∈ K)
    (hexp : ∀ y : E, D y / y ∈ K → y ∈ K)
    (V : Submodule (constants D) E) [FiniteDimensional (constants D) V]
    (hV : ∀ y ∈ V, y ∈ S) (hstable : ∀ y ∈ V, δ y ∈ V) :
    ∀ y ∈ V, δ y = 0 := by
  intro y hy
  by_contra hn
  letI := isAlgClosed_constants D
  let L := (overSubfield δ (constants D) fun a ha => hδ a (hC ha)).toLinearMap
  let W := V.map L
  have hW : W ≤ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact hstable w hw
  have hT : ∀ v ∈ W, L v ∈ W := fun v hv => ⟨v, hW hv, rfl⟩
  let T : Module.End (constants D) W := L.restrict hT
  letI : Nontrivial W := ⟨⟨⟨δ y, y, hy, rfl⟩, 0, fun h => hn (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨w, hw, hwv⟩ := v.property
  have hne : (v : E) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have he : δ (v : E) = (μ : E) * (v : E) := congrArg Subtype.val hv.apply_eq_smul
  exact no_image_eigenvector D δ K S hDS hδ hker hcomm hprim hexp
    (hV w hw) (hV v (hW v.property)) hwv hne μ.property he

end Stiefel
