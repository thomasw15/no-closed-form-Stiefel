import Stiefel.PainlevePlace
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# Differentiation at a ramified place

Write V for a discrete multiplicative valuation. Comparing an element x
with the clock T via the unit x^(log V(T)) / T^(log V(x)) reduces the
derivative calculation to units. The same comparison, applied to a
generator minus its residue, proves the strict bound on derivatives of units.
-/

noncomputable section
open WithZero
namespace Stiefel.Painleve
variable {F : Type} [Field F] {D : Derivation ℤ F F} {T x : F}

private lemma log_pow (D : Derivation ℤ F F) (hx : x ≠ 0) (m : ℤ) :
    D (x^m) / x^m = (m : F) * (D x / x) := by
  rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp

private lemma log_div (D : Derivation ℤ F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a/b) / (a/b) = D a / a - D b / b := by
  rw [D.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

namespace Adic
variable (V : Valuation F ℤᵐ⁰)

lemma sub_lt {a b : F} (h : V (a-b) < V b) : V a = V b := by
  have u := V.map_add (a-b) b
  rw [sub_add_cancel] at u
  have w := V.map_sub a (a-b)
  rw [sub_sub_cancel] at w
  exact le_antisymm (u.trans (max_le h.le le_rfl)) ((le_max_iff.mp w).resolve_right h.not_ge)

lemma log_ne {a : F} (h : V a ≠ 1) (ha : a ≠ 0) : (V a).log ≠ 0 := by
  intro he
  apply h
  rw [← exp_log ((V.ne_zero_iff).mpr ha), he, exp_zero]

lemma comparison (D : Derivation ℤ F F) (hT : T ≠ 0) (hx : x ≠ 0) :
    ∃ u, V u = 1 ∧ D u / u =
      ((V T).log : F) * (D x / x) - ((V x).log : F) * (D T / T) := by
  let m := (V T).log
  let n := (V x).log
  refine ⟨x^m / T^n, ?_, ?_⟩
  · rw [map_div₀, map_zpow₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero _ ((V.ne_zero_iff).mpr hT))]
    have he : (V x ^ m).log = (V T ^ n).log := by
      rw [log_zpow, log_zpow, smul_eq_mul, smul_eq_mul]; exact mul_comm ..
    calc
      _ = exp (V x ^ m).log := (exp_log (zpow_ne_zero _ ((V.ne_zero_iff).mpr hx))).symm
      _ = _ := he ▸ exp_log (zpow_ne_zero _ ((V.ne_zero_iff).mpr hT))
  · rw [log_div _ (zpow_ne_zero _ hx) (zpow_ne_zero _ hT), log_pow _ hx, log_pow _ hT]

/-- A strict bound on the derivatives of the generators modulo their
residues propagates to the whole valuation ring. -/
theorem strict_bound (D : Derivation ℤ F F) (hT : T ≠ 0) (ht : V T < 1)
    (hZ : ∀ n : ℤ, n ≠ 0 → V (n : F) = 1)
    (hmax : ∃ a, V a < 1 ∧ ∀ y, V y ≤ 1 →
      V (D y) < V (D T / T) ∨ V (D y) ≤ V (D a))
    (hd : D T ≠ 0) : ∀ y, V y ≤ 1 → V (D y) < V (D T / T) := by
  obtain ⟨a, ha, hm⟩ := hmax
  have ht0 := (V.ne_zero_iff).mpr (div_ne_zero hd hT)
  suffices h : V (D a) < V (D T / T) from
    fun y hy => (hm y hy).elim id (fun h' => h'.trans_lt h)
  by_contra! h
  have hp := lt_of_lt_of_le (pos_of_ne_zero ht0) h
  have h0 : a ≠ 0 := fun e => by simp [e] at hp
  obtain ⟨u, hu, he⟩ := comparison V D hT h0
  have hb := (hm u hu.le).elim (fun e => e.le.trans h) id
  have hh := V.map_add (D u/u) (((V a).log : F) * (D T / T))
  rw [he, sub_add_cancel, map_mul, hZ _ (log_ne V ht.ne hT), one_mul,
    ← he, map_div₀ V (D u), hu, div_one, map_mul, hZ _ (log_ne V ha.ne h0), one_mul] at hh
  have hh' := hh.trans (max_le hb h)
  rw [map_div₀, div_le_iff₀ (pos_of_ne_zero ((V.ne_zero_iff).mpr h0))] at hh'
  exact (mul_lt_of_lt_one_right hp ha).not_ge hh'

theorem derivative (D : Derivation ℤ F F) (hT : T ≠ 0) (ht : V T < 1)
    (hZ : ∀ n : ℤ, n ≠ 0 → V (n : F) = 1)
    (hu : ∀ y, V y ≤ 1 → V (D y) < V (D T / T))
    (hx : x ≠ 0) (hn : V x ≠ 1) : V (D x / x) = V (D T / T) := by
  obtain ⟨u, he, hw⟩ := comparison V D hT hx
  have hh := hu u he.le
  have heq : V (D u/u) = V (D u) := by rw [map_div₀, he, div_one]
  rw [← heq, hw] at hh
  have hs : V (((V x).log : F) * (D T / T)) = V (D T / T) := by
    rw [map_mul, hZ _ (log_ne V hn hx), one_mul]
  have hs' := sub_lt V (hh.trans_eq hs.symm)
  rwa [hs, map_mul, hZ _ (log_ne V ht.ne hT), one_mul] at hs'

/-- Here T has a simple zero on the base curve and DT has a simple pole.
An arbitrary ramification index upstairs is absorbed by the normalization. -/
theorem normalized [CharZero F] {K : Subfield F} (hs : ∀ x ∈ K, D x ∈ K)
    (hT : T ≠ 0) (ht : V T < 1) (hd : V (D T) = (V T)⁻¹)
    (hk : ∀ x ∈ K, x ≠ 0 → V x = 1)
    (hu : ∀ y, V y ≤ 1 → V (D y) < V (D T / T)) :
    ∃ P : Place D K, ∀ y, V y = (V T)⁻¹ → P.ord y = -(1/2) := by
  have hn := (V.ne_zero_iff).mpr hT
  have hD : V (D T / T) = (V T)⁻¹ / V T := by rw [map_div₀, hd]
  have hD0 : V (D T / T) ≠ 0 := by rw [hD]; exact div_ne_zero (inv_ne_zero hn) hn
  have hlog : (V (D T / T)).log = -2 * (V T).log := by
    rw [hD, WithZero.log_div (inv_ne_zero hn) hn, log_inv]; ring
  have hlt : ((V T).log : ℚ) < 0 := by
    have h := (log_lt_log hn one_ne_zero).mpr ht
    rw [log_one] at h
    exact_mod_cast h
  let r : ℚ := 2 * (V T).log
  have hr : r < 0 := by unfold r; linarith
  let ord := fun x : F => ((V x).log : ℚ) / r
  have hz : ord 0 = 0 := by simp [ord]
  have hZ (n : ℤ) (h : n ≠ 0) : V (n : F) = 1 := by
    by_cases h0 : (n : F) = 0
    · exact False.elim (h (by exact_mod_cast h0))
    exact hk _ (intCast_mem K n) h0
  have deriv {x : F} (h : ord x ≠ 0) : D x ≠ 0 ∧ ord (D x) = ord x - 1 := by
    have hx : x ≠ 0 := fun e => h (e ▸ hz)
    have h1 : V x ≠ 1 := fun he => h (by simp [ord, he])
    have hd' := derivative V D hT ht hZ hu hx h1
    rw [map_div₀] at hd'
    have hne : V (D x) ≠ 0 := fun e => hD0 (by rw [← hd', e, zero_div])
    have e := congrArg WithZero.log hd'
    rw [WithZero.log_div hne ((V.ne_zero_iff).mpr hx), hlog] at e
    refine ⟨(V.ne_zero_iff).mp hne, ?_⟩
    have e' : ((V (D x)).log : ℚ) - (V x).log = -2 * ((V T).log : ℚ) := by exact_mod_cast e
    unfold ord
    field_simp [hr.ne]
    unfold r
    linarith
  refine ⟨⟨ord, ?_, ?_, ?_, hs, fun {_} h => (deriv h).2, fun {_} h => (deriv h).1, ?_⟩, ?_⟩
  · intro x y hx hy
    simp only [ord, map_mul, log_mul ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy),
      Int.cast_add, add_div]
  · intro x y h
    by_cases hx : x = 0
    · rw [hx, zero_add]; exact min_le_right _ _
    by_cases hy : y = 0
    · rw [hy, add_zero]; exact min_le_left _ _
    have aux {w} (hw : w ≠ 0) (he : V (x+y) ≤ V w) : ord w ≤ ord (x+y) := by
      unfold ord
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr hr.le)
      exact_mod_cast (log_le_log ((V.ne_zero_iff).mpr h) ((V.ne_zero_iff).mpr hw)).mpr he
    exact (le_max_iff.mp (V.map_add x y)).elim
      (fun he => (min_le_left ..).trans (aux hx he)) (fun he => (min_le_right ..).trans (aux hy he))
  · intro x hx
    by_cases hx0 : x = 0
    · rwa [hx0]
    simp [ord, hk x hx hx0]
  · intro x hx
    by_cases h : D x = 0
    · rw [h, hz]; norm_num
    have hx0 : x ≠ 0 := fun e => h (by rw [e,map_zero])
    have h1 : V x = 1 := by
      by_contra hh
      have hlog' : ((V x).log : ℚ) ≠ 0 := by exact_mod_cast log_ne V hh hx0
      exact div_ne_zero hlog' hr.ne hx
    have hl := (log_lt_log ((V.ne_zero_iff).mpr h) hD0).mpr (hu x h1.le)
    rw [hlog] at hl
    apply (lt_div_iff_of_neg hr).mpr
    unfold r
    have hq : ((V (D x)).log : ℚ) < -2 * ((V T).log : ℚ) := by exact_mod_cast hl
    linarith
  · intro y hy
    change ord y = _
    unfold ord r
    rw [hy, log_inv, Int.cast_neg]
    field_simp [hlt.ne]

end Adic
end Stiefel.Painleve
