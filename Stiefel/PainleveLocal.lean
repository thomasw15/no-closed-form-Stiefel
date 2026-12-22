import Stiefel.PainleveRamification
import Stiefel.PainleveReduction
import Stiefel.PainleveInteger

/-!
# The local obstruction for a fixed solution

Work in the finite extension C(T)(u,v). The simple poles of DT and Dw
force a half-integral order for Dw, while the regular coordinates for
the relevant Painlevé equation force every such order to be integral.
-/

noncomputable section
open Polynomial IntermediateField

namespace Stiefel.Painleve
open PainleveConj

variable {E : Type} [Field E] {D : Derivation ℤ E E} {K A : Subfield E} {s u v T w : E}

private def restrictD (D : Derivation ℤ E E) (S : Subfield E)
    (hs : ∀ y ∈ S, D y ∈ S) : Derivation ℤ S S :=
  Derivation.mk'
    { toFun := fun y => ⟨D y.val, hs _ y.property⟩
      map_add' := fun y z => Subtype.ext (map_add D y.val z.val)
      map_smul' := fun r y => Subtype.ext (map_smul D.toLinearMap r y.val) }
    (fun y z => Subtype.ext (D.leibniz y.val z.val))

private lemma stable_base (hA : ∀ y ∈ A, ∃ a ∈ A, ∃ b ∈ A, D y = a + b / T)
    (hT : ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ D T = a + b / T) :
    ∀ x ∈ A⟮T⟯.toSubfield, D x ∈ A⟮T⟯.toSubfield := by
  have h (x : E) (hx : ∃ a ∈ A, ∃ b ∈ A, D x = a + b / T) :
      D x ∈ A⟮T⟯.toSubfield := by
    obtain ⟨a, ha, b, hb, e⟩ := hx
    rw [e]
    exact add_mem (base_le A _ ha) (div_mem (base_le A _ hb) (self A T))
  intro x hx
  change x ∈ A⟮T⟯ at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    obtain ⟨a, ha, b, hb, _, e⟩ := hT
    exact h _ ⟨a, ha, b, hb, e⟩
  | algebraMap a => exact h _ (hA _ a.property)
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)
  | inv x hx dx =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) _)) dx

private lemma pair_lift {F : Type} [Field F] (i : F →+* E)
    (h : ∀ x ∈ K, x ∈ i.range) (U V W : F) (hw : i W ∈ K⟮i U,i V⟯) :
    W ∈ (K.comap i)⟮U,V⟯ := by
  let B := (K.comap i)⟮U,V⟯.toSubfield
  have hk : K ≤ B.map i := by
    intro x hx
    obtain ⟨y,rfl⟩ := h x hx
    exact ⟨y, base_le (K.comap i) _ hx, rfl⟩
  have le := pair_le (x := i U) (y := i V) hk
    ⟨U,left _ _ _,rfl⟩ ⟨V,right _ _ _,rfl⟩
  obtain ⟨z,hz,e⟩ := le hw
  rwa [← i.injective e]

private lemma fraction_base (A : Subfield E) {T : E} (ht : Transcendental A T) :
    let L := A⟮T⟯
    let t : L := ⟨T, self A T⟩
    letI : Algebra A[X] L := (aeval t : A[X] →ₐ[A] L).toRingHom.toAlgebra
    IsFractionRing A[X] L := by
  let L := A⟮T⟯
  let t : L := ⟨T, self A T⟩
  letI : Algebra A[X] L := (aeval t : A[X] →ₐ[A] L).toRingHom.toAlgebra
  have e (p : A[X]) : L.val (algebraMap A[X] L p) = aeval T p :=
    (aeval_algHom_apply L.val t p).symm
  letI : FaithfulSMul A[X] L := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    intro p q hpq
    apply transcendental_iff_injective.mp ht
    rw [← e, ← e, hpq])
  apply IsFractionRing.of_field A[X] L
  intro z
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff A z.val).mp z.property
  refine ⟨p,q,L.val.injective ?_⟩
  rw [map_div₀]
  exact h.trans (congrArg₂ (· / ·) (e p).symm (e q).symm)

theorem localObstruction : LocalObstruction := by
  intro E _ _ D K A _ s u v T w hc hk hKA hs ds du he hw tt au av da dt dw
  let L := A⟮T⟯
  let F := L⟮u,v⟯
  have kl : K ≤ L.toSubfield := hKA.trans (base_le A _)
  have lf : L.toSubfield ≤ F.toSubfield := base_le L.toSubfield _
  have kf := kl.trans lf
  have hf : ∀ y ∈ F.toSubfield, D y ∈ F.toSubfield :=
    he.stable (hc.trans kl) (stable_base da dt) (kl hs) du
  let d : Derivation ℤ F F := restrictD D F.toSubfield hf
  let j := F.val.toRingHom
  have hj (a : F) : D (j a) = j (d a) := rfl
  let B := K.comap j
  have bs : ∀ x ∈ B, d x ∈ B := fun x hx => hk _ hx
  have bc : constants d ≤ B := by
    intro a ha
    apply hc
    rw [mem_constants, hj]
    exact (congrArg j (mem_constants.mp ha)).trans (map_zero j)
  let S : F := ⟨s,kf hs⟩
  let U : F := ⟨u,mem_adjoin_pair_left L u v⟩
  let V : F := ⟨v,mem_adjoin_pair_right L u v⟩
  let W : F := ⟨w,pair_le (x := u) (y := v) kf U.property V.property hw⟩
  let t : L := ⟨T,self A T⟩
  let t' : F := algebraMap L F t
  have lift (x : E) (hx : x ∈ K) : x ∈ j.range := ⟨⟨x,kf hx⟩,rfl⟩
  have eq : Equation d S U V := Equation.of_map j hj he fun a h => lift a (hc h)
  have wmem : W ∈ B⟮U,V⟯ := pair_lift j lift U V W hw
  have dS : d S = 1 := Subtype.ext ds
  have dU : d U = V := Subtype.ext du
  letI : Algebra A[X] L := (aeval t : A[X] →ₐ[A] L).toRingHom.toAlgebra
  letI : IsFractionRing A[X] L := fraction_base A tt
  letI : FiniteDimensional L F := finiteDimensional_adjoin_pair au.isIntegral av.isIntegral
  letI : Algebra A[X] F := ((algebraMap L F).comp (algebraMap A[X] L)).toAlgebra
  letI : IsScalarTower A[X] L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i := (algebraMap L F).comp (algebraMap A L)
  have hi (a : A) : i a = algebraMap A[X] F (C a) := congrArg (algebraMap L F) (aeval_C t a).symm
  have ht : t' = algebraMap A[X] F X := congrArg (algebraMap L F) (aeval_X t).symm
  have hb (x : F) (hx : x ∈ B) : ∃ a, x = i a := ⟨⟨x.val,hKA hx⟩,rfl⟩
  have dA (y : A) : ∃ a b, d (i y) = i a + i b / t' := by
    obtain ⟨a,ha,b,hb',e⟩ := da _ y.property
    exact ⟨⟨a,ha⟩,⟨b,hb'⟩,Subtype.ext e⟩
  have pole (y : F) (h : ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ D y.val = a + b / T) :
      ∃ a b, b ≠ 0 ∧ d y = i a + i b / t' := by
    obtain ⟨a,ha,b,hb',hn,e⟩ := h
    exact ⟨⟨a,ha⟩,⟨b,hb'⟩,fun hz => hn (congrArg Subtype.val hz),Subtype.ext e⟩
  obtain ⟨P,hP⟩ := Adic.critical_place (L := L) d B bs i hi hb t' W ht dA (pole t' dt) (pole W dw)
  have hdu : d U = d S * V := dU.trans (by rw [dS,one_mul])
  have fu := eq.frac P bc (show S ∈ B from hs) (dS.trans_ne one_ne_zero) hdu
  have fv := P.frac_deriv fu
  have fv' : P.Frac V := (congrArg P.Frac dU).mp fv
  exact P.frac_not_half fu fv' wmem hP

end Stiefel.Painleve
