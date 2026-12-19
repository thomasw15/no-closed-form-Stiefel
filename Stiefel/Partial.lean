import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Differentiation with a transcendental parameter

A derivation with prescribed value on one transcendental element extends to
the ambient field. We lift the identity map to the dual numbers, using formal
smoothness of a characteristic-zero field over a polynomial subring.
-/

noncomputable section
open Polynomial TrivSqZeroExt

namespace Stiefel

private theorem smooth_over_subring (R E : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [Field E] [Algebra R E] [FaithfulSMul R E] : Algebra.FormallySmooth R E := by
  letI := FractionRing.liftAlgebra R E
  letI := FractionRing.isScalarTower_liftAlgebra R E
  haveI : Algebra.FormallySmooth R (FractionRing R) :=
    .of_isLocalization (nonZeroDivisors R)
  haveI : Algebra.FormallySmooth (FractionRing R) E := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (FractionRing R) E
    haveI := hs.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hs.1
  exact .comp R (FractionRing R) E

/-- Extend prescribed first-order data on a subring to a derivation
of the ambient field. The first component of the dual numbers records
the given embedding and the second component records the derivative. -/
theorem extend_jet {K R E : Type*} [CommRing K] [CommRing R] [IsDomain R] [CharZero R]
    [Field E] [Algebra K R] [Algebra K E] (i : R →ₐ[K] E) (hi : Function.Injective i)
    (j : R →ₐ[K] TrivSqZeroExt E E) (hj : ∀ p, (j p).fst = i p) :
    ∃ δ : Derivation K E E, ∀ p, δ (i p) = (j p).snd := by
  letI : Algebra R E := i.toRingHom.toAlgebra
  letI : Algebra R (TrivSqZeroExt E E) := j.toRingHom.toAlgebra
  letI : FaithfulSMul R E :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  haveI := smooth_over_subring R E
  let g : TrivSqZeroExt E E →ₐ[R] E :=
    { (fstHom K E E).toRingHom with
      commutes' := hj }
  have hg : Function.Surjective g := fun y ↦ ⟨⟨y, 0⟩, rfl⟩
  have hnil : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq E E⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R E) g hg hnil
  have hl (y : E) : (l y).fst = y :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R E) g hg hnil y
  have hcomm (p : R) : l (i p) = j p := l.commutes p
  let f : E →ₐ[K] TrivSqZeroExt E E :=
    { l.toRingHom with
      commutes' := fun a ↦ by
        change l (algebraMap K E a) = _
        simpa only [AlgHom.commutes] using hcomm (algebraMap K R a) }
  let δ : E →ₗ[K] E := ((sndHom E E).restrictScalars K).comp f.toLinearMap
  have prod (a b : E) : δ (a * b) = a • δ b + b • δ a := by
    change (l (a * b)).snd = a • (l b).snd + b • (l a).snd
    rw [map_mul, snd_mul, hl, hl, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul, smul_eq_mul, mul_comm (l a).snd]
  refine ⟨Derivation.mk' δ prod, ?_⟩
  intro p
  change (l (i p)).snd = _
  rw [hcomm]

/-- Take a partial derivative with respect to any chosen transcendental
element. No finite-generation hypothesis is needed on the ambient field. -/
theorem exists_partial {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    [CharZero E] {x : E} (hx : Transcendental K x) : ∃ δ : Derivation K E E, δ x = 1 := by
  let t : TrivSqZeroExt E E := ⟨x, 1⟩
  let i : K[X] →ₐ[K] E := aeval x
  let j : K[X] →ₐ[K] TrivSqZeroExt E E := aeval t
  obtain ⟨δ, hδ⟩ := extend_jet i (transcendental_iff_injective.mp hx) j
    (fun p ↦ (aeval_algHom_apply (fstHom K E E) t p).symm)
  refine ⟨δ, ?_⟩
  have e : δ (aeval x (X : K[X])) = (aeval t (X : K[X])).snd := hδ X
  rw [aeval_X, aeval_X] at e
  exact e

end Stiefel
