import Stiefel.Closed

/-!
# From the scalar equations in §2 to closure under systems

A polynomial in `y` and `y'` is a polynomial in the outer variable `y'`
with polynomial coefficients in the inner variable `y`. For a scalar linear
equation, the companion system has coordinates `y, D y, …, D^[n-1] y`.
-/

namespace Stiefel.FormulaClosed

open Polynomial IntermediateField

variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}

/-- The first-order equation `p(y,D y) = 0`, with `p` any nonzero bivariate polynomial. -/
theorem algebraicODE (h : FormulaClosed D K) (y : E) (p : K[X][X])
    (hp : p ≠ 0) (he : p.eval₂ (aeval y : K[X] →ₐ[K] E).toRingHom (D y) = 0) :
    y ∈ K := by
  by_cases ha : IsAlgebraic K y
  · exact h.algebraic y ha
  -- When y is transcendental, evaluating the inner variable preserves nonvanishing.
  let u : K⟮y⟯ := ⟨y, mem_adjoin_simple_self K y⟩
  let ev := (aeval u : K[X] →ₐ[K] K⟮y⟯).toRingHom
  have e : (algebraMap K⟮y⟯ E).comp ev = (aeval y : K[X] →ₐ[K] E).toRingHom := by
    apply RingHom.ext
    intro q
    exact (aeval_algHom_apply K⟮y⟯.val u q).symm
  have hinj : Function.Injective ev := by
    intro r t hrt
    apply transcendental_iff_injective.mp ha
    exact DFunLike.congr_fun e r |>.symm.trans
      ((congrArg (algebraMap K⟮y⟯ E) hrt).trans (DFunLike.congr_fun e t))
  apply h.firstOrder
  refine ⟨p.map ev, (Polynomial.map_ne_zero_iff hinj).mpr hp, ?_⟩
  rw [aeval_def, Polynomial.eval₂_map, e]
  exact he

/-- Any-order homogeneous linear equation with a nonzero leading coefficient.
The omitted top derivative has coefficient `c`; the other coefficients are `a`. -/
theorem linearODE (h : FormulaClosed D K) (y : E) {n : ℕ} (a : Fin n → E) (c : E)
    (ha : ∀ j, a j ∈ K) (hc : c ∈ K) (hn : c ≠ 0)
    (he : c * D^[n] y + ∑ j : Fin n, a j * D^[j.val] y = 0) : y ∈ K := by
  classical
  by_cases hzero : n = 0
  · subst n
    have hy : c * y = 0 := by simpa using he
    rw [(mul_eq_zero.mp hy).resolve_left hn]
    exact K.zero_mem
  let w := fun i : Fin n => D^[i.val] y
  let A : Matrix (Fin n) (Fin n) E := Matrix.of fun i j =>
    if i.val + 1 < n then
      if j.val = i.val + 1 then 1 else 0
    else -(c⁻¹ * a j)
  have hA : ∀ i j, A i j ∈ K := by
    intro i j
    simp only [A, Matrix.of_apply]
    split
    · split
      · exact K.one_mem
      · exact K.zero_mem
    · exact neg_mem (mul_mem (inv_mem hc) (ha j))
  have hw : ∀ i, D (w i) = ∑ j, A i j * w j := by
    intro i
    change D (D^[i.val] y) = _
    rw [← Function.iterate_succ_apply' (⇑D) i.val y]
    by_cases hi : i.val + 1 < n
    · let k : Fin n := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single k]
      · simp [A, hi, k, w]
      · intro j _ hj
        have hj' : j.val ≠ i.val + 1 := fun heq => hj (Fin.ext heq)
        simp [A, hi, hj']
      · simp
    · have hi' : i.val.succ = n := by omega
      rw [hi']
      simp only [A, Matrix.of_apply, if_neg hi, w, neg_mul, mul_assoc,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [eq_neg_of_add_eq_zero_right he, mul_neg, neg_neg, inv_mul_cancel_left₀ hn]
  exact h.linear n A hA w hw ⟨0, Nat.pos_of_ne_zero hzero⟩

/-- Primitives of available functions are available. -/
theorem primitive (h : FormulaClosed D K) {y : E} (hy : D y ∈ K) : y ∈ K :=
  h.firstOrder y ((isAlgebraic_algebraMap (A := E) (⟨D y, hy⟩ : K)).tower_top _)

/-- The logarithm equation, expressed without choosing a branch. -/
theorem logarithm (h : FormulaClosed D K) {u y : E} (hu : u ∈ K)
    (he : D y = D u / u) : y ∈ K :=
  h.primitive (he.symm ▸ div_mem (h.stable u hu) hu)

/-- The exponential equation, allowing arbitrary multiplicative constants. -/
theorem exponential (h : FormulaClosed D K) {u y : E} (hu : u ∈ K)
    (he : D y = y * D u) : y ∈ K := by
  apply h.firstOrder
  rw [he]
  have hm : y * D u ∈ K⟮y⟯ :=
    mul_mem (mem_adjoin_simple_self _ _) (K⟮y⟯.algebraMap_mem ⟨D u, h.stable u hu⟩)
  exact isAlgebraic_algebraMap (⟨_, hm⟩ : K⟮y⟯)

end Stiefel.FormulaClosed
