import Stiefel.Partial
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Card

/-!
# A constant infinitesimal symmetry of a fundamental matrix

For a fundamental matrix satisfying `D Y = A Y`, consider all matrices `B`
with `δ Y = Y B`, where `δ` vanishes on the coefficient field. Their space
is stable under entrywise differentiation, by taking the commutator of
`D` and `δ`. We choose a matrix of least support among those arising from a
derivation moving a specified element. After normalizing one entry to
one, the commutator must fix that element. Elimination then shows the
normalized matrix itself is constant.
-/

noncomputable section

namespace Stiefel

variable {E : Type} [Field E] {n : ℕ}

private abbrev Sq (n : ℕ) (E : Type) := Matrix (Fin n) (Fin n) E

private lemma deriv_mul (D : Derivation ℤ E E) (M N : Sq n E) :
    (M * N).map D = M * N.map D + M.map D * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  exact mul_comm _ _

private def admissible (K : Subfield E) (Y B : Sq n E) : Prop :=
  ∃ δ : Derivation ℤ E E, (∀ y ∈ K, δ y = 0) ∧ Y.map δ = Y * B

private lemma admissible.deriv {K : Subfield E} {Y B : Sq n E} (h : admissible K Y B)
    (D : Derivation ℤ E E) (hDK : ∀ y ∈ K, D y ∈ K) (A : Sq n E)
    (hA : ∀ j k, A j k ∈ K) (hDY : Y.map D = A * Y) :
    admissible K Y (B.map D) := by
  obtain ⟨δ, hK, hδ⟩ := h
  refine ⟨⁅D, δ⁆, fun y hy => ?_, ?_⟩
  · rw [Derivation.commutator_apply, hK y hy, map_zero, hK _ (hDK _ hy), sub_zero]
  have ha : A.map δ = 0 := Matrix.ext fun j k => hK (A j k) (hA j k)
  have hbr : Y.map (⁅D, δ⁆ : Derivation ℤ E E) = (Y.map δ).map D - (Y.map D).map δ := by
    ext i j
    exact Derivation.commutator_apply _
  rw [hbr, hδ, hDY, deriv_mul, deriv_mul, hDY, ha, Matrix.zero_mul, add_zero,
    hδ, Matrix.mul_assoc, add_sub_cancel_right]

private def support (B : Sq n E) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun ij => B ij.1 ij.2 ≠ 0

private lemma mem_support {B : Sq n E} {ij : Fin n × Fin n} :
    ij ∈ support B ↔ B ij.1 ij.2 ≠ 0 := by
  classical
  simp [support]

private lemma some_entry {B : Sq n E} (h : B ≠ 0) : ∃ j k, B j k ≠ 0 := by
  by_contra! h'
  exact h (Matrix.ext h')

private lemma smaller {B C : Sq n E} (h : ∀ i j, B i j = 0 → C i j = 0)
    {i j : Fin n} (hb : B i j ≠ 0) (hc : C i j = 0) :
    (support C).card < (support B).card := by
  apply Finset.card_lt_card
  have hs : support C ⊆ support B := by
    intro p hp
    exact mem_support.mpr (fun h0 => mem_support.mp hp (h _ _ h0))
  exact (Finset.ssubset_iff_of_subset hs).mpr
    ⟨(i,j), mem_support.mpr hb, fun hh => mem_support.mp hh hc⟩

/-- A partial derivative moving a prescribed transcendental element can
be chosen so that the right logarithmic derivative of `Y` is constant.
This statement allows `B = 0` if the element can move while fixing `Y`. -/
theorem horizontal_moving [CharZero E] (D : Derivation ℤ E E) (K : Subfield E)
    (hDK : ∀ y ∈ K, D y ∈ K) {n : ℕ} (A Y : Matrix (Fin n) (Fin n) E)
    (hA : ∀ j k, A j k ∈ K) (hY : IsUnit Y) (hDY : ∀ j k, D (Y j k) = (A * Y) j k)
    (x : E) (hx : Transcendental K x) :
    ∃ (δ : Derivation ℤ E E) (B : Matrix (Fin n) (Fin n) E),
      (∀ y ∈ K, δ y = 0) ∧ (∀ j k, D (B j k) = 0) ∧
      (∀ j k, δ (Y j k) = (Y * B) j k) ∧ δ x ≠ 0 := by
  classical
  let P (l : ℕ) : Prop := ∃ (B : Sq n E) (δ : Derivation ℤ E E),
    (∀ y ∈ K, δ y = 0) ∧ Y.map δ = Y * B ∧ δ x ≠ 0 ∧ (support B).card = l
  have hex : ∃ l, P l := by
    obtain ⟨d, hd⟩ := exists_partial hx
    let δ := d.restrictScalars ℤ
    obtain ⟨Z, hZ⟩ := hY.exists_right_inv
    let B := Z * Y.map δ
    have he : Y.map δ = Y * B := by
      rw [show B = Z * Y.map δ by rfl, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
    exact ⟨_, B, δ, fun y hy => d.map_algebraMap (⟨y, hy⟩ : K), he,
      fun h => one_ne_zero (hd.symm.trans h), rfl⟩
  obtain ⟨B, δ, hK, hδ, hmove, hmin⟩ := Nat.find_spec hex
  have fixes (C : Sq n E) (d : Derivation ℤ E E) (hk : ∀ y ∈ K, d y = 0)
      (hd : Y.map d = Y * C) (hlt : (support C).card < (support B).card) : d x = 0 := by
    by_contra hn
    have hle := Nat.find_min' hex (m := (support C).card) ⟨_, d, hk, hd, hn, rfl⟩
    exact not_lt_of_ge hle (hmin ▸ hlt)
  by_cases hb : B = 0
  · exact ⟨δ, B, hK, fun i j => by simp [hb], Matrix.ext_iff.mpr hδ, hmove⟩
  obtain ⟨i, j, hij⟩ := some_entry hb
  let a := (B i j)⁻¹
  let C := a • B
  have hcij : C i j = 1 := inv_mul_cancel₀ hij
  have hk : ∀ y ∈ K, (a • δ) y = 0 := fun y hy => by simp [hK y hy]
  have he : Y.map (a • δ : Derivation ℤ E E) = Y * C := by
    rw [show C = a • B by rfl, Matrix.mul_smul, ← hδ]
    rfl
  have hc : admissible K Y C := ⟨_, hk, he⟩
  obtain ⟨d, hkd, hd⟩ := hc.deriv D hDK A hA (Matrix.ext hDY)
  have hs (p q : Fin n) (hp : B p q = 0) : C.map D p q = 0 := by simp [C, hp]
  have hdx := fixes _ _ hkd hd (smaller hs hij (by rw [Matrix.map_apply, hcij,
    Derivation.map_one_eq_zero]))
  have hzero : C.map D = 0 := by
    by_contra hne
    obtain ⟨p, q, hpq⟩ := some_entry hne
    let c := B p q / (C.map D p q)
    have hd' : Y.map (δ - c • d : Derivation ℤ E E) = Y * (B - c • C.map D) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, ← hδ, ← hd]
      rfl
    have hlt : (support (B - c • C.map D)).card < (support B).card := by
      refine smaller (fun i j h => ?_) (fun h => hpq (hs _ _ h)) ?_
      · rw [Matrix.sub_apply, Matrix.smul_apply, h, hs i j h, smul_zero, sub_zero]
      · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, show c = _ by rfl]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpq).symm
    have hfix := fixes _ _ (fun y hy => by simp [hK _ hy, hkd _ hy]) hd' hlt
    exact hmove (by simpa [hdx] using hfix)
  exact ⟨a • δ, C, hk, Matrix.ext_iff.mpr hzero, Matrix.ext_iff.mpr he,
    mul_ne_zero (inv_ne_zero hij) hmove⟩

/-- In particular a transcendental entry can be moved. -/
theorem horizontal_derivation [CharZero E] (D : Derivation ℤ E E) (K : Subfield E)
    (hDK : ∀ y ∈ K, D y ∈ K) {n : ℕ} (A Y : Matrix (Fin n) (Fin n) E)
    (hA : ∀ j k, A j k ∈ K) (hY : IsUnit Y) (hDY : ∀ j k, D (Y j k) = (A * Y) j k)
    (hn : ∃ j k, ¬ IsAlgebraic K (Y j k)) :
    ∃ (δ : Derivation ℤ E E) (B : Matrix (Fin n) (Fin n) E),
      (∀ y ∈ K, δ y = 0) ∧ (∀ j k, D (B j k) = 0) ∧
      (∀ j k, δ (Y j k) = (Y * B) j k) ∧ (∃ j k, δ (Y j k) ≠ 0) := by
  obtain ⟨j, k, h⟩ := hn
  obtain ⟨δ, B, hk, hd, he, hm⟩ := horizontal_moving D K hDK A Y hA hY hDY _ h
  exact ⟨δ, B, hk, hd, he, j, k, hm⟩

end Stiefel
