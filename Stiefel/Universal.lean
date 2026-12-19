import Stiefel.Partial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# An extension containing fundamental solution matrices

Adjoin independent indeterminates for the entries of one matrix per
linear system over the starting field. The determinant of each matrix is
nonzero by specialization to the identity. Prescribe the derivative of
every indeterminate using its system and extend to an algebraic closure
of the fraction field. No assertion is made that the constants stay fixed.
-/

noncomputable section
open MvPolynomial TrivSqZeroExt

namespace Stiefel
namespace Universal

private structure Slot (E : Type) where
  n : ℕ
  A : Matrix (Fin n) (Fin n) E
  row : Fin n
  col : Fin n

private abbrev P (E : Type) [Field E] := MvPolynomial (Slot E) E

variable {E F : Type} [Field E] [Field F]

private def generic {n : ℕ} (A : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n) (Fin n) (P E) :=
  Matrix.of fun j k ↦ X ⟨n, A, j, k⟩

private lemma generic_det {n : ℕ} (A : Matrix (Fin n) (Fin n) E) : (generic A).det ≠ 0 := by
  let ev : P E →+* E := eval fun s ↦ (1 : Matrix (Fin s.n) (Fin s.n) E) s.row s.col
  have hv : ev.mapMatrix (generic A) = 1 := by
    ext j k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact eval_X _
  intro he
  have h := congrArg ev he
  rw [RingHom.map_det, hv, Matrix.det_one, map_zero] at h
  exact one_ne_zero h

private def coeffJet (D : Derivation ℤ E E) (i : E →+* F) : E →+* TrivSqZeroExt F F where
  toFun a := ⟨i a, i (D a)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp only [snd_mul, fst_mk, snd_mk, Derivation.leibniz, smul_eq_mul, map_add,
        map_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [mul_comm (i (D a))]

private def entryJet (m : P E →+* F) (s : Slot E) : TrivSqZeroExt F F :=
  ⟨m (X s), (s.A.map (m.comp C) * (generic s.A).map m) s.row s.col⟩

private lemma prescribe [CharZero E] (D : Derivation ℤ E E)
    (m : P E →+* F) (hm : Function.Injective m) :
    ∃ d : Derivation ℤ F F, (∀ x, d ((m.comp C) x) = (m.comp C) (D x)) ∧
      ∀ n (A : Matrix (Fin n) (Fin n) E), ∃ Y : Matrix (Fin n) (Fin n) F,
        IsUnit Y ∧ ∀ j k, d (Y j k) = (A.map (m.comp C) * Y) j k := by
  let j := eval₂Hom (coeffJet D (m.comp C)) (entryJet m)
  have he : (fstHom F F F).toRingHom.comp j = m := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, show j (C a) = _ from eval₂Hom_C _ _ a]
      rfl
    · intro s
      rw [RingHom.comp_apply, show j (X s) = _ from eval₂Hom_X' _ _ s]
      rfl
  obtain ⟨d, hd⟩ := extend_jet m.toIntAlgHom hm j.toIntAlgHom (fun p ↦ DFunLike.congr_fun he p)
  have ej (p : P E) : d (m p) = (j p).snd := hd p
  refine ⟨d, ?_, ?_⟩
  · intro x
    rw [RingHom.comp_apply, ej, show j (C x) = _ from eval₂Hom_C _ _ x]
    rfl
  · intro n A
    refine ⟨(generic A).map m, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
      exact (map_ne_zero_iff m hm).mpr (generic_det A)
    · intro r k
      change d (m (X ⟨n, A, r, k⟩)) = _
      rw [ej, show j (X ⟨n, A, r, k⟩) = _ from eval₂Hom_X' _ _ _]
      rfl

end Universal

open Universal in
/-- One algebraically closed differential extension suffices for all
finite-dimensional linear systems over the given differential field. -/
theorem universal_extension {E : Type} [Field E] [CharZero E] (D : Derivation ℤ E E) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : IsAlgClosed F)
      (i : E →+* F) (d : Derivation ℤ F F),
      (∀ x, d (i x) = i (D x)) ∧
      ∀ n (A : Matrix (Fin n) (Fin n) E), ∃ Y : Matrix (Fin n) (Fin n) F,
        IsUnit Y ∧ ∀ j k, d (Y j k) = (A.map i * Y) j k := by
  let L := FractionRing (P E)
  let F := AlgebraicClosure L
  let m := (algebraMap L F).comp (algebraMap (P E) L)
  have hm : Function.Injective m :=
    (algebraMap L F).injective.comp (IsFractionRing.injective (P E) L)
  exact ⟨F, inferInstance, inferInstance, inferInstance, m.comp C, prescribe D m hm⟩

end Stiefel
