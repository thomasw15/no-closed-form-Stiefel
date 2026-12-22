import Stiefel.PainleveHighRegular

/-!
# Local regularization of Painlevé V and VI

For a finite solution, use the zero chart unless the solution approaches
one or (for VI) the moving point `t`. At a pole, change to the reciprocal
coordinate. The regularity tests in each chart use the orders of its
denominators and place no nonvanishing conditions on the four parameters.
-/

noncomputable section
namespace Stiefel.Painleve.Place

open High

variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}
variable (P : Place D K) {t u v a b c d : E}

private theorem chart_params (R : Subring E) (hK : ∀ y ∈ K, y ∈ R)
    (ht : t ∈ K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    t ∈ R ∧ t⁻¹ ∈ R ∧ (t - 1)⁻¹ ∈ R ∧ (2 : E)⁻¹ ∈ R ∧
    a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R :=
  ⟨hK _ ht, hK _ (inv_mem ht), hK _ (inv_mem (sub_mem ht (one_mem K))),
    hK _ (inv_mem (by simp)), hK _ ha, hK _ hb, hK _ hc, hK _ hd⟩

private lemma deriv_num (D : Derivation ℤ E E) (n : ℕ) [n.AtLeastTwo] :
    D (ofNat(n) : E) = 0 := D.map_natCast n

private theorem inv_velocity (hu : D u = v) : D u⁻¹ = -v / u ^ 2 := by
  rw [D.leibniz_inv, hu, smul_eq_mul, div_eq_mul_inv, inv_pow]
  ring

private theorem inv_accel (hu : D u = v) (hu0 : u ≠ 0) :
    D (-v / u ^ 2) = 2 * v ^ 2 / u ^ 3 - D v / u ^ 2 := by
  simp only [map_neg, D.leibniz_pow, D.leibniz_div, hu, nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem translated_unit (hp : 0 < P.ord (u - t)) (ht : t ∈ K) (ht0 : t ≠ 0) :
    P.ord u = 0 := by
  simpa using P.ord_sub_eq_zero hp (neg_mem ht) (neg_ne_zero.mpr ht0)

variable [CharZero E]

set_option maxHeartbeats 1000000

private theorem five_chart (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (ha : a ∈ K) (hb : b ∈ K) (hdb : D b = 0) (hc : c ∈ K) (hd : d ∈ K)
    (ht0 : t ≠ 0) (hu0 : u ≠ 0) (hu1 : u - 1 ≠ 0)
    (hv : D v = rhs5 t u v a b c d) (hr : P.Reg u) (h1 : P.ord (u - 1) = 0) :
    P.Good u := by
  rw [five_zero a b c d v ht0 hu0 hu1] at hv
  refine P.high_simple (W := 0) hr hu0 hu hv ?_ ?_ ?_
  · exact div_mem (mul_mem (by simp) hb) (pow_mem ht _)
  · simp only [D.leibniz, D.leibniz_pow, D.leibniz_div, deriv_num, hdt, hdb,
      nsmul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · intro R hK hU hI
    obtain ⟨rt, it, it1, i2, ra, rb, rc, rd⟩ := chart_params R hK ht ha hb hc hd
    have iu1 := hI _ (sub_mem hU (one_mem R)) h1
    high_ring

/-- The solution of V is a quotient of elements with regular derivatives. -/
theorem five (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (ha : a ∈ K) (hda : D a = 0) (hb : b ∈ K) (hdb : D b = 0)
    (hc : c ∈ K) (hdc : D c = 0) (hd : d ∈ K) (hdd : D d = 0)
    (ht0 : t ≠ 0) (hu0 : u ≠ 0) (hu1 : u - 1 ≠ 0)
    (hv : D v = rhs5 t u v a b c d) : P.Frac u := by
  by_cases hr : P.Reg u
  · apply P.frac_good
    by_cases h1 : P.ord (u - 1) = 0
    · exact P.five_chart ht hdt hu ha hb hdb hc hd ht0 hu0 hu1 hv hr h1
    have hx := P.reg_sub hr (P.reg_of_mem (one_mem K))
    have hp := lt_of_le_of_ne hx (Ne.symm h1)
    have hplus : u - 1 + 1 ≠ 0 := by simpa using hu0
    have dx : D (u - 1) = v := by rw [map_sub, D.map_one_eq_zero, sub_zero, hu]
    have dv : D v = rhs5 t (u - 1 + 1) v a b c d := by simpa using hv
    rw [five_one a b c d v ht0 hu1 hplus] at dv
    suffices H : P.Good (u - 1) by simpa using P.good_add H (P.good_of_mem (one_mem K))
    refine P.high_double hx hu1 hplus dx dv ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact mul_mem (by simp) hd
    · exact div_mem (neg_mem (by simp)) ht
    · exact add_mem (div_mem (mul_mem (by simp) hc) ht) (mul_mem (by simp) hd)
    · simp [D.leibniz, deriv_num, hdd]
    · simp only [D.leibniz_div, map_neg, deriv_num, hdt, smul_eq_mul]
      field_simp
      ring
    · simp only [map_add, D.leibniz, D.leibniz_div, deriv_num, hdt, hdc, hdd, smul_eq_mul]
      field_simp
      ring
    · intro R hK hX hI
      obtain ⟨rt, it, it1, i2, ra, rb, rc, rd⟩ := chart_params R hK ht ha hb hc hd
      have hunit : P.ord (u - 1 + 1) = 0 := by
        simpa using P.translated_unit hp (one_mem K) one_ne_zero
      have iu := hI _ (add_mem hX (one_mem R)) hunit
      high_ring
  · have hp : 0 < P.ord u⁻¹ := by rw [P.ord_inv]; exact neg_pos.mpr (lt_of_not_ge hr)
    have h1 := P.ord_sub_eq_zero hp (one_mem K) one_ne_zero
    have hi : u⁻¹ - 1 ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he, P.ord_one] at hp
      exact lt_irrefl _ hp
    have dv : D (-v / u ^ 2) = rhs5 t u⁻¹ (-v / u ^ 2) (-b) (-a) (-c) d := by
      rw [inv_accel hu hu0, hv, five_inv a b c d v ht0 hu0 hu1]
    have H := P.five_chart ht hdt (inv_velocity hu) (neg_mem hb) (neg_mem ha)
      (by rw [map_neg, hda, neg_zero]) (neg_mem hc) hd ht0 (inv_ne_zero hu0) hi dv hp.le h1
    simpa using P.frac_inv (P.frac_good H)

/-- The solution of VI is a quotient of elements with regular derivatives. -/
theorem six (ht : t ∈ K) (hdt : D t = 1) (hu : D u = v)
    (ha : a ∈ K) (hda : D a = 0) (hb : b ∈ K) (hdb : D b = 0)
    (hc : c ∈ K) (hdc : D c = 0) (hd : d ∈ K) (hdd : D d = 0)
    (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0) (hu0 : u ≠ 0) (hu1 : u - 1 ≠ 0) (hut : u - t ≠ 0)
    (hv : D v = rhs6 t u v a b c d) : P.Frac u := by
  have ht1K := sub_mem ht (one_mem K)
  by_cases hr : P.Reg u
  · apply P.frac_good
    by_cases h1 : P.ord (u - 1) = 0
    · by_cases hT : P.ord (u - t) = 0
      · rw [six_zero a b c d v ht0 ht1 hu0 hu1 hut] at hv
        refine P.high_simple (W := 2 * (2 * b / (t - 1) ^ 2) / (t * (u - t)))
          hr hu0 hu hv ?_ ?_ ?_
        · exact div_mem (mul_mem (by simp) hb) (pow_mem ht1K _)
        · simp only [map_sub, D.leibniz, D.leibniz_pow, D.leibniz_div, D.map_one_eq_zero,
            deriv_num, hdt, hdb, nsmul_eq_mul, smul_eq_mul]
          field_simp
          ring
        · intro R hK hU hI
          obtain ⟨rt, it, it1, i2, ra, rb, rc, rd⟩ := chart_params R hK ht ha hb hc hd
          have iu1 := hI _ (sub_mem hU (one_mem R)) h1
          have iut := hI _ (sub_mem hU rt) hT
          high_ring
      · have hx := P.reg_sub hr (P.reg_of_mem ht)
        have hp := lt_of_le_of_ne hx (Ne.symm hT)
        have h0 := P.translated_unit hp ht ht0
        have dx : D (u - t) = v - 1 := by rw [map_sub, hdt, hu]
        have dv : D (v - 1) = rhs6 t u v a b c d := by
          rw [map_sub, D.map_one_eq_zero, sub_zero, hv]
        rw [six_moving a b c d v ht0 ht1 hu0 hu1 hut] at dv
        suffices H : P.Good (u - t) by simpa using P.good_add H (P.good_of_mem ht)
        refine P.high_simple
          (W := 2 * (2 * d - 1) * (1 / (t * u) + 1 / ((t - 1) * (u - 1))))
          hx hut dx dv ?_ ?_ ?_
        · exact sub_mem (mul_mem (by simp) hd) (one_mem K)
        · simp only [map_sub, D.leibniz, D.map_one_eq_zero, deriv_num, hdd, smul_eq_mul]
          field_simp
          ring
        · intro R hK hX hI
          obtain ⟨rt, it, it1, i2, ra, rb, rc, rd⟩ := chart_params R hK ht ha hb hc hd
          have hU : u ∈ R := by simpa using add_mem hX rt
          have iu := hI _ hU h0
          have iu1 := hI _ (sub_mem hU (one_mem R)) h1
          high_ring
    · have hx := P.reg_sub hr (P.reg_of_mem (one_mem K))
      have hp := lt_of_le_of_ne hx (Ne.symm h1)
      have h0 := P.translated_unit hp (one_mem K) one_ne_zero
      have hT : P.ord (u - t) = 0 := by
        simpa using P.ord_sub_eq_zero hp ht1K ht1
      have dx : D (u - 1) = v := by rw [map_sub, D.map_one_eq_zero, sub_zero, hu]
      rw [six_one a b c d v ht0 ht1 hu0 hu1 hut] at hv
      suffices H : P.Good (u - 1) by simpa using P.good_add H (P.good_of_mem (one_mem K))
      refine P.high_simple (W := 2 * (-2 * c / t ^ 2) / ((t - 1) * (u - t)))
        hx hu1 dx hv ?_ ?_ ?_
      · exact div_mem (mul_mem (neg_mem (by simp)) hc) (pow_mem ht _)
      · simp only [map_neg, D.leibniz, D.leibniz_pow, D.leibniz_div, deriv_num,
          hdt, hdc, nsmul_eq_mul, smul_eq_mul]
        field_simp
        ring
      · intro R hK hX hI
        obtain ⟨rt, it, it1, i2, ra, rb, rc, rd⟩ := chart_params R hK ht ha hb hc hd
        have hU : u ∈ R := by simpa using add_mem hX (one_mem R)
        have iu := hI _ hU h0
        have iut := hI _ (sub_mem hU rt) hT
        high_ring
  · have hp : 0 < P.ord u⁻¹ := by rw [P.ord_inv]; exact neg_pos.mpr (lt_of_not_ge hr)
    have htp : 0 < P.ord (t * u⁻¹) := by
      rwa [P.ord_mul ht0 (inv_ne_zero hu0), P.base ht, zero_add]
    have h1 : P.ord (1 - u⁻¹) = 0 := by
      rw [← neg_sub, P.ord_neg]
      exact P.ord_sub_eq_zero hp (one_mem K) one_ne_zero
    have hT : P.ord (1 - t * u⁻¹) = 0 := by
      rw [← neg_sub, P.ord_neg]
      exact P.ord_sub_eq_zero htp (one_mem K) one_ne_zero
    have hne : 1 - t * u⁻¹ ≠ 0 := by
      rw [show 1 - t * u⁻¹ = (u - t) / u by field_simp]
      exact div_ne_zero hut hu0
    have dv := inv_accel hu hu0
    rw [hv, six_inv a b c d v ht0 ht1 hu0 hu1 hut] at dv
    suffices H : P.Good u⁻¹ by simpa using P.frac_inv (P.frac_good H)
    refine P.high_simple (W := 2 * (-2 * a / (t ^ 2 * (t - 1) ^ 2)) / (1 - t * u⁻¹))
      hp.le (inv_ne_zero hu0) (inv_velocity hu) dv ?_ ?_ ?_
    · exact div_mem (mul_mem (neg_mem (by simp)) ha)
        (mul_mem (pow_mem ht _) (pow_mem ht1K _))
    · simp only [map_neg, map_sub, D.leibniz, D.leibniz_pow, D.leibniz_div,
        D.map_one_eq_zero, deriv_num, hdt, hda, nsmul_eq_mul, smul_eq_mul]
      field_simp
      ring
    · intro R hK hX hI
      obtain ⟨rt, it, it1, i2, ra, rb, rc, rd⟩ := chart_params R hK ht ha hb hc hd
      have iu1 := hI _ (sub_mem (one_mem R) hX) h1
      have iut := hI _ (sub_mem (one_mem R) (mul_mem rt hX)) hT
      high_ring

end Stiefel.Painleve.Place
