import Stiefel.PainleveIntegral

/-!
# Constructing the critical place

The coefficients are in an algebraically closed field k. In a finite
extension of k(T) we choose a prime of the integral closure over (T).
The hypotheses give simple poles for DT and Dw. Normalizing with respect
to differential time gives order -1/2 for Dw.
-/

noncomputable section
open Polynomial IsDedekindDomain WithZero

namespace Stiefel.Painleve.Adic
variable {k L F : Type} [Field k] [Field L] [Field F]

private theorem choose_prime (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B]
    [Algebra k[X] B] [Algebra.IsIntegral k[X] B] [FaithfulSMul k[X] B] :
    ∃ q : HeightOneSpectrum B, algebraMap k[X] B X ∈ q.asIdeal := by
  let P : Ideal k[X] := Ideal.span {X}
  haveI : P.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hi := FaithfulSMul.algebraMap_injective k[X] B
  obtain ⟨I,hI,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B)
    P (by intro x hx; rw [(map_eq_zero_iff _ hi).mp (RingHom.mem_ker.mp hx)]; exact zero_mem _)
  have hm : algebraMap k[X] B X ∈ I := by
    change X ∈ Ideal.comap (algebraMap k[X] B) I
    rw [he]; exact Ideal.subset_span (Set.mem_singleton _)
  have hn : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, map_eq_zero_iff _ hi] at hm
    exact X_ne_zero hm
  exact ⟨⟨I,hI,hn⟩,hm⟩

private theorem trivial (V : Valuation F ℤᵐ⁰) (i : k →+* F)
    (h : ∀ a, V (i a) ≤ 1) {a : k} (ha : a ≠ 0) : V (i a) = 1 := by
  have hn := (V.ne_zero_iff).mpr ((map_ne_zero_iff i i.injective).mpr ha)
  have hh := h a⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (pos_of_ne_zero hn)] at hh
  exact le_antisymm (h a) hh

private lemma leading (V : Valuation F ℤᵐ⁰) (i : k →+* F) (hc : ∀ a, V (i a) ≤ 1)
    {T : F} (hT : T ≠ 0) (ht : V T < 1) {a b : k} (hb : b ≠ 0) :
    V (i a + i b / T) = (V T)⁻¹ := by
  have he : V (i b / T) = (V T)⁻¹ := by rw [map_div₀, trivial V i hc hb, one_div]
  apply Eq.trans _ he
  apply sub_lt V
  rw [add_sub_cancel_right, he]
  exact (hc a).trans_lt ((one_lt_inv₀ (pos_of_ne_zero ((V.ne_zero_iff).mpr hT))).mpr ht)

variable [IsAlgClosed k] [CharZero L] [CharZero F]
  [Algebra k[X] L] [IsFractionRing k[X] L] [Algebra L F] [FiniteDimensional L F]
  [Algebra k[X] F] [IsScalarTower k[X] L F]

include L in
theorem critical_place (D : Derivation ℤ F F) (K : Subfield F)
    (hs : ∀ x ∈ K, D x ∈ K) (i : k →+* F) (hi : ∀ a, i a = algebraMap k[X] F (C a))
    (hk : ∀ x ∈ K, ∃ a, x = i a) (T w : F) (ht : T = algebraMap k[X] F X)
    (hc : ∀ y, ∃ a b, D (i y) = i a + i b / T)
    (hT : ∃ a b, b ≠ 0 ∧ D T = i a + i b / T)
    (hw : ∃ a b, b ≠ 0 ∧ D w = i a + i b / T) :
    ∃ P : Place D K, P.ord (D w) = -(1/2) := by
  let B := integralClosure k[X] F
  letI : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain k[X] L F B
  letI : IsFractionRing B F := IsIntegralClosure.isFractionRing_of_finite_extension k[X] L F B
  letI : Module.Finite k[X] B := IsIntegralClosure.finite k[X] L F B
  letI : Algebra.IsIntegral k[X] B := IsIntegralClosure.isIntegral_algebra k[X] F
  have hinj : Function.Injective (algebraMap k[X] F) := by
    rw [IsScalarTower.algebraMap_eq k[X] L F]
    exact (algebraMap L F).injective.comp (IsFractionRing.injective k[X] L)
  letI : FaithfulSMul k[X] B := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    intro x y h
    apply hinj
    rw [IsScalarTower.algebraMap_apply k[X] B F, IsScalarTower.algebraMap_apply k[X] B F, h])
  obtain ⟨q,hq⟩ := choose_prime k B
  let V := q.valuation F
  have h1 (a : k) : V (i a) ≤ 1 := by
    rw [hi, IsScalarTower.algebraMap_apply k[X] B F, show V = q.valuation F from rfl,
      q.valuation_of_algebraMap]
    exact q.intValuation_le_one _
  have h2 : V T < 1 := by
    rw [ht, IsScalarTower.algebraMap_apply k[X] B F, show V = q.valuation F from rfl,
      q.valuation_of_algebraMap, q.intValuation_lt_one_iff_mem]
    exact hq
  have hn : T ≠ 0 := by rw [ht]; exact (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have h3 := (V.ne_zero_iff).mpr hn
  have h4 : 1 < (V T)⁻¹ := (one_lt_inv₀ (pos_of_ne_zero h3)).mpr h2
  have h5 (x : F) (hx : x ∈ K) (h : x ≠ 0) : V x = 1 := by
    obtain ⟨a,rfl⟩ := hk x hx
    exact trivial V i h1 (fun e => h (by rw [e,map_zero]))
  obtain ⟨a,b,hb,e⟩ := hT
  have hd : V (D T) = (V T)⁻¹ := by rw [e]; exact leading V i h1 hn h2 hb
  have hm : (V T)⁻¹ < V (D T/T) := by
    rw [map_div₀, hd, div_eq_mul_inv]
    exact lt_mul_of_one_lt_right (inv_pos.mpr (pos_of_ne_zero h3)) h4
  have hC (y : k) : V (D (algebraMap k[X] F (C y))) ≤ (V T)⁻¹ := by
    obtain ⟨a',b',e'⟩ := hc y
    rw [← hi, e']
    by_cases h0 : b' = 0
    · rw [h0,map_zero,zero_div,add_zero]; exact (h1 _).trans h4.le
    exact (leading V i h1 hn h2 h0).le
  have bound := small_max D q hq _ _ hm hC (by rw [← ht]; exact hd.le)
  have hu := strict_bound V D hn h2
    (fun n hn => h5 _ (K.intCast_mem n) (by exact_mod_cast hn)) bound
    ((V.ne_zero_iff).mp (hd ▸ inv_ne_zero h3))
  obtain ⟨P,hP⟩ := normalized V hs hn h2 hd h5 hu
  obtain ⟨a',b',hb',e'⟩ := hw
  exact ⟨P,hP _ (by rw [e']; exact leading V i h1 hn h2 hb')⟩

end Stiefel.Painleve.Adic
