import Stiefel.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A differential place and its regular differential ring

Orders are scaled so differentiation drops the order of a nonunit by one.
The value assigned to zero is a bookkeeping convention. An element is good
when it and every derivative are regular. Fractions of good elements can
have poles, but cannot have nonintegral order.
-/

noncomputable section
namespace Stiefel.Painleve
variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}

structure Place (D : Derivation ℤ E E) (K : Subfield E) where
  ord : E → ℚ
  ord_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  ord_add : ∀ {x y}, x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)
  base : ∀ {x}, x ∈ K → ord x = 0
  stable : ∀ x ∈ K, D x ∈ K
  ord_deriv : ∀ {x}, ord x ≠ 0 → ord (D x) = ord x - 1
  deriv_ne : ∀ {x}, ord x ≠ 0 → D x ≠ 0
  deriv_unit : ∀ {x}, ord x = 0 → -1 < ord (D x)

namespace Place
variable (P : Place D K) {a b c d x y v z : E}

def Reg (x : E) : Prop := 0 ≤ P.ord x
def Good (x : E) : Prop := ∀ n : ℕ, P.Reg (D^[n] x)
def Frac (x : E) : Prop := ∃ a b, P.Good a ∧ P.Good b ∧ b ≠ 0 ∧ x = a/b

@[simp] theorem ord_zero : P.ord 0 = 0 := P.base (zero_mem _)
@[simp] theorem ord_one : P.ord 1 = 0 := P.base (one_mem _)

theorem ne_of_ord (h : P.ord x ≠ 0) : x ≠ 0 := fun e => h (e ▸ P.ord_zero)

@[simp] theorem ord_inv (x : E) : P.ord x⁻¹ = -P.ord x := by
  by_cases h : x = 0
  · simp [h]
  have he := P.ord_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, P.ord_one] at he
  linarith

@[simp] theorem ord_neg (x : E) : P.ord (-x) = P.ord x := by
  by_cases h : x = 0
  · simp [h]
  have he := P.ord_mul (neg_ne_zero.mpr (one_ne_zero : (1 : E) ≠ 0)) h
  rwa [neg_one_mul, P.base (neg_mem (one_mem K)), zero_add] at he

theorem reg_of_mem (h : x ∈ K) : P.Reg x := le_of_eq (P.base h).symm

theorem reg_add (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x+y) := by
  by_cases h : x + y = 0
  · simp [h, Reg]
  exact (le_min hx hy).trans (P.ord_add h)

theorem reg_neg (hx : P.Reg x) : P.Reg (-x) := by simpa [Reg] using hx

theorem reg_sub (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x-y) := by
  rw [sub_eq_add_neg]; exact P.reg_add hx (P.reg_neg hy)

theorem reg_mul (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x*y) := by
  by_cases h : x * y = 0
  · simp [h, Reg]
  rw [Reg, P.ord_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact add_nonneg hx hy

theorem reg_pow (hx : P.Reg x) (n : ℕ) : P.Reg (x^n) := by
  induction n with
  | zero => simp [Reg]
  | succ _ ih => rw [pow_succ]; exact P.reg_mul ih hx

theorem reg_inv (h : P.ord x = 0) : P.Reg x⁻¹ := by simp [Reg, h]

theorem reg_deriv (h : P.Reg x) : -1 < P.ord (D x) := by
  rcases lt_or_eq_of_le h with hp|he
  · rw [P.ord_deriv hp.ne']; linarith
  · exact P.deriv_unit he.symm

theorem reg_of_sq (h : P.Reg (v^2)) : P.Reg v := by
  by_cases hz : v = 0
  · simp [hz, Reg]
  rw [Reg, sq, P.ord_mul hz hz] at h
  unfold Reg; linarith

theorem ord_sub_eq_zero (hx : 0 < P.ord x) (hy : y ∈ K) (hy0 : y ≠ 0) :
    P.ord (x-y) = 0 := by
  have h := P.reg_sub (le_of_lt hx) (P.reg_of_mem hy)
  have he : x + -(x - y) ≠ 0 := by simpa using hy0
  have u := P.ord_add he
  rw [P.ord_neg, show x + -(x-y) = y by ring, P.base hy] at u
  exact le_antisymm ((min_le_iff.mp u).resolve_left hx.not_ge) h

private def Above (r : ℚ) (x : E) : Prop := x = 0 ∨ r < P.ord x

private theorem above_add {r : ℚ} (hx : P.Above r x) (hy : P.Above r y) : P.Above r (x+y) := by
  rcases hx with rfl|hx
  · rwa [zero_add]
  rcases hy with rfl|hy
  · rw [add_zero]; exact .inr hx
  by_cases h : x+y = 0
  · exact .inl h
  exact .inr (lt_of_lt_of_le (lt_min hx hy) (P.ord_add h))

private theorem above_mul {r : ℚ} (h : r < P.ord x + P.ord y) : P.Above r (x*y) := by
  by_cases e : x*y = 0
  · exact .inl e
  exact .inr (by rwa [P.ord_mul (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)])

private theorem above_reg {r : ℚ} (hx : P.Reg x) (hy : P.Above r y) : P.Above r (x*y) := by
  rcases hy with rfl|hy
  · exact .inl (mul_zero _)
  exact P.above_mul (lt_of_lt_of_le hy (le_add_of_nonneg_left hx))

private theorem above_ne {r : ℚ} (hx : P.Above r x) (h : x ≠ 0) : r < P.ord x :=
  hx.resolve_left h

private theorem reg_of_above (h : P.ord z < 0 → P.Above (P.ord z - 1) (D z)) : P.Reg z := by
  by_contra! hn
  have hz := lt_of_not_ge (show ¬0 ≤ P.ord z from hn)
  exact (P.above_ne (h hz) (P.deriv_ne hz.ne)).ne (P.ord_deriv hz.ne).symm

theorem reg_affine_deriv (hx : P.Reg x) (hv : D x = v) (ha : P.Reg a) (hb : P.Reg b)
    (hc : P.Reg c) (hd : P.Reg d) (he : D z = (a*v + b)*z + (c*v + d)) : P.Reg z := by
  have h := P.reg_deriv hx
  rw [hv] at h
  apply P.reg_of_above
  intro hz
  rw [he, add_mul, mul_assoc]
  unfold Reg at hb hd
  exact P.above_add (P.above_add (P.above_reg ha (P.above_mul (by linarith)))
    (P.above_mul (by linarith))) (P.above_add (P.above_reg hc (.inr (by linarith)))
      (.inr (by linarith)))

theorem reg_linear (ha : P.Reg a) (hb : P.Reg b) (he : D x = a*x+b) : P.Reg x := by
  apply P.reg_of_above
  intro hx
  unfold Reg at ha hb
  rw [he]
  exact P.above_add (P.above_mul (by linarith)) (.inr (by linarith))

theorem reg_quadratic_deriv (hx : P.Reg x) (hv : D x = v) (ha : P.Reg a)
    (hb : P.Reg b) (hc : P.Reg c) (he : D v = a * v^2 + b*v + c) : P.Reg v := by
  have h := P.reg_deriv hx
  rw [hv] at h
  apply P.reg_of_above
  intro hz
  unfold Reg at hb hc
  rw [he, sq]
  exact P.above_add (P.above_add (P.above_reg ha (P.above_mul (by linarith)))
    (P.above_mul (by linarith))) (.inr (by linarith))

private def level : ℕ → Subring E
  | 0 => { carrier := {x | P.Reg x}
           add_mem' := P.reg_add
           mul_mem' := P.reg_mul
           neg_mem' := P.reg_neg
           zero_mem' := P.reg_of_mem (zero_mem _)
           one_mem' := P.reg_of_mem (one_mem _) }
  | n + 1 =>
    let R : Subring E := level n
    { carrier := {x | x ∈ R ∧ D x ∈ R}
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
      neg_mem' := fun ha => ⟨neg_mem ha.1, by rw [map_neg]; exact neg_mem ha.2⟩
      zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
      one_mem' := ⟨one_mem _, by rw [D.map_one_eq_zero]; exact zero_mem _⟩ }

private theorem level_base (n : ℕ) : ∀ x ∈ K, x ∈ P.level n := by
  induction n with
  | zero => exact fun _ hx => P.reg_of_mem hx
  | succ n ih => exact fun x hx => ⟨ih _ hx, ih _ (P.stable x hx)⟩

private theorem level_inv (n : ℕ) : ∀ x ∈ P.level n, P.ord x = 0 → x⁻¹ ∈ P.level n := by
  induction n with
  | zero => exact fun _ _ h => P.reg_inv h
  | succ n ih =>
    intro x hx h
    have hm := ih x hx.1 h
    refine ⟨hm, ?_⟩
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hm _)) hx.2

private theorem level_iter (n : ℕ) (h : x ∈ P.level n) : P.Reg (D^[n] x) := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih h.2

theorem good_system (S : Set E) (hr : ∀ x ∈ S, P.Reg x)
    (hd : ∀ R : Subring E, (∀ x ∈ K, x ∈ R) → (∀ x ∈ S, x ∈ R) →
      (∀ x ∈ R, P.ord x = 0 → x⁻¹ ∈ R) → ∀ x ∈ S, D x ∈ R) : ∀ x ∈ S, P.Good x := by
  have h (n : ℕ) : ∀ x ∈ S, x ∈ P.level n := by
    induction n with
    | zero => exact hr
    | succ n ih => exact fun x hx => ⟨ih x hx, hd _ (P.level_base n) ih (P.level_inv n) x hx⟩
  exact fun x hx n => P.level_iter n (h n x hx)

theorem good_of_mem (hx : x ∈ K) : P.Good x := fun n => P.level_iter n (P.level_base n _ hx)

theorem good_deriv (hx : P.Good x) : P.Good (D x) := fun n => hx (n+1)

private theorem good_level (hx : P.Good x) (n : ℕ) : x ∈ P.level n := by
  induction n generalizing x with
  | zero => exact hx 0
  | succ n ih => exact ⟨ih hx, ih (P.good_deriv hx)⟩

theorem good_add (hx : P.Good x) (hy : P.Good y) : P.Good (x+y) :=
  fun n => P.level_iter n (add_mem (P.good_level hx n) (P.good_level hy n))

theorem good_mul (hx : P.Good x) (hy : P.Good y) : P.Good (x*y) :=
  fun n => P.level_iter n (mul_mem (P.good_level hx n) (P.good_level hy n))

theorem good_neg (hx : P.Good x) : P.Good (-x) :=
  fun n => P.level_iter n (neg_mem (P.good_level hx n))

theorem good_sub (hx : P.Good x) (hy : P.Good y) : P.Good (x-y) :=
  fun n => P.level_iter n (sub_mem (P.good_level hx n) (P.good_level hy n))

theorem frac_good (h : P.Good x) : P.Frac x :=
  ⟨x, 1, h, P.good_of_mem (one_mem _), one_ne_zero, (div_one _).symm⟩

theorem frac_inv (h : P.Frac x) : P.Frac x⁻¹ := by
  obtain ⟨a,b,ha,hb,_,rfl⟩ := h
  by_cases hz : a = 0
  · simp only [hz, zero_div, inv_zero]
    exact P.frac_good (P.good_of_mem (zero_mem _))
  exact ⟨b, a, hb, ha, hz, inv_div ..⟩

theorem frac_of_mem (h : x ∈ K) : P.Frac x := P.frac_good (P.good_of_mem h)

theorem frac_add (hx : P.Frac x) (hy : P.Frac y) : P.Frac (x+y) := by
  obtain ⟨a,b,ha,hb,hb0,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,hd0,rfl⟩ := hy
  exact ⟨_,_,P.good_add (P.good_mul ha hd) (P.good_mul hc hb), P.good_mul hb hd,
    mul_ne_zero hb0 hd0, by field_simp⟩

theorem frac_mul (hx : P.Frac x) (hy : P.Frac y) : P.Frac (x*y) := by
  obtain ⟨a,b,ha,hb,hb0,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,hd0,rfl⟩ := hy
  exact ⟨_,_,P.good_mul ha hc, P.good_mul hb hd, mul_ne_zero hb0 hd0, div_mul_div_comm ..⟩

theorem frac_neg (hx : P.Frac x) : P.Frac (-x) := by
  obtain ⟨a,b,ha,hb,hb0,rfl⟩ := hx
  exact ⟨_,_,P.good_neg ha,hb,hb0,(neg_div ..).symm⟩

theorem frac_sub (hx : P.Frac x) (hy : P.Frac y) : P.Frac (x-y) := by
  rw [sub_eq_add_neg]; exact P.frac_add hx (P.frac_neg hy)

theorem frac_deriv (hx : P.Frac x) : P.Frac (D x) := by
  obtain ⟨a,b,ha,hb,hb0,rfl⟩ := hx
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, sq]
  exact ⟨_,_,P.good_sub (P.good_mul hb (P.good_deriv ha)) (P.good_mul ha (P.good_deriv hb)),
    P.good_mul hb hb, mul_ne_zero hb0 hb0, by field_simp⟩

end Place
end Stiefel.Painleve
