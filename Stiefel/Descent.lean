import Stiefel.RankOne
import Stiefel.Maximal

/-!
# Closing a maximal differential subfield under first-order equations

We first recover both logarithms by differentiation. The parameter itself
can be treated as a primitive, so the base case needs no separate analysis.
-/

noncomputable section

namespace Stiefel
open IntermediateField Polynomial
variable {E : Type} [Field E] {D : Derivation ℤ E E} {K : Subfield E}

theorem algebraic_of_mem {a : E} (ha : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (⟨a, ha⟩ : K)

theorem quadratic_root {a b c x : E} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hn : a ≠ 0) (he : a * x ^ 2 + b * x + c = 0) : IsAlgebraic K x := by
  let A : K := ⟨a, ha⟩
  let B : K := ⟨b, hb⟩
  let C₀ : K := ⟨c, hc⟩
  refine ⟨C A * X ^ 2 + C B * X + C C₀, ?_, ?_⟩
  · intro h
    have h2 := congrArg (fun p : K[X] => p.coeff 2) h
    simp at h2
    exact hn (congrArg Subtype.val h2)
  · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
    exact he

theorem reciprocal_root {x : E} (hn : x ≠ 0) (h : x + x⁻¹ ∈ K) : IsAlgebraic K x := by
  apply quadratic_root (one_mem K) (neg_mem h) (one_mem K) one_ne_zero
  field_simp
  ring

private theorem adjoin_deriv {x : E} (hK : ∀ y ∈ K, D y ∈ K)
    (hd : IsAlgebraic K⟮x⟯ (D x)) :
    ∀ a ∈ K⟮x⟯.toSubfield, IsAlgebraic K⟮x⟯.toSubfield (D a) := by
  intro a ha
  change a ∈ K⟮x⟯ at ha
  induction ha using IntermediateField.adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact hd
  | algebraMap y => exact algebraic_of_mem (base_le K _ (hK y y.property))
  | add a b _ _ hi hj => rw [map_add]; exact hi.add hj
  | inv a ha hi =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact (algebraic_of_mem (neg_mem (pow_mem (inv_mem ha) _))).mul hi
  | mul a b ha hb hi hj =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((algebraic_of_mem ha).mul hj).add ((algebraic_of_mem hb).mul hi)

namespace Phase

variable [CharZero E] (p : Phase D)

/-- Recover both additive phases over the algebraic closure of K(x). -/
theorem no_rank_one (h : MaximalDifferentialField D p.x K) (hr : IsAlgebraic K⟮p.x⟯ p.r)
    (hd : IsAlgebraic K⟮p.x⟯ (D p.x)) : False := by
  let F := K⟮p.x⟯.toSubfield
  let L := (algebraicClosure F E).toSubfield
  have stable : ∀ y ∈ L, D y ∈ L := closure_stable D F (adjoin_deriv h.stable hd)
  have fx : p.x ∈ F := mem_adjoin_simple_self _ _
  have lx : p.x ∈ L := base_le F _ fx
  have fc : p.c ∈ F := base_le K _ (h.consts p.dc)
  have lc : p.c ∈ L := base_le F _ fc
  have lr : p.r ∈ L := mem_algebraicClosure_iff.mpr hr
  have lf : p.f ∈ L := by
    apply mem_algebraicClosure_iff.mpr
    apply reciprocal_root p.f_ne
    rw [p.curve]
    exact mul_mem fc (add_mem fx (inv_mem fx))
  have lg : p.g ∈ L := by
    have e : p.g = p.c * (p.x - p.x⁻¹) / (p.f - p.f⁻¹) := (eq_div_iff p.fdiff).mpr p.slope
    rw [e]
    exact div_mem (mul_mem lc (sub_mem lx (inv_mem lx))) (sub_mem lf (inv_mem lf))
  have da : D p.a ∈ L := by rw [p.logx]; exact div_mem (stable _ lx) lx
  have db : D p.b ∈ L := by rw [p.logf]; exact div_mem (stable _ lf) lf
  have lb : p.b ∈ L := by
    have e : p.b = (D p.r - D p.a - p.g * D p.b) / D p.g := by
      apply (eq_div_iff p.dg).mpr
      rw [p.inverse, map_add, D.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact div_mem (sub_mem (sub_mem (stable _ lr) da) (mul_mem lg db)) (stable _ lg)
  have la : p.a ∈ L := by
    rw [show p.a = p.r - p.g * p.b by rw [p.inverse, add_sub_cancel_right]]
    exact sub_mem lr (mul_mem lg lb)
  exact p.obstruction h.consts h.stable h.trans (mem_algebraicClosure_iff.mp lf)
    (mem_algebraicClosure_iff.mp la) (mem_algebraicClosure_iff.mp lb)

theorem parameter (h : MaximalDifferentialField D p.x K) : p.r ∈ K := by
  by_contra hn
  have he : D p.r ∈ K := by rw [p.dr]; exact h.consts p.di
  obtain ⟨hr, hd⟩ := h.exchange hn ((algebraic_of_mem he).tower_top _)
  exact p.no_rank_one h hr hd

/-- No new solution of a first-order algebraic ODE is needed outside K. -/
theorem firstOrder (h : MaximalDifferentialField D p.x K) (y : E) (hy : IsAlgebraic K⟮y⟯ (D y)) : y ∈ K := by
  by_contra hn
  exact p.no_rank_one h ((algebraic_of_mem (p.parameter h)).tower_top _) (h.exchange hn hy).2

theorem primitive (h : MaximalDifferentialField D p.x K) (y : E) (hy : D y ∈ K) : y ∈ K :=
  p.firstOrder h y ((algebraic_of_mem hy).tower_top _)

theorem exponential (h : MaximalDifferentialField D p.x K) (y : E) (hy : D y / y ∈ K) : y ∈ K := by
  by_cases hz : y = 0
  · rw [hz]; exact zero_mem _
  apply p.firstOrder h
  have hy' : D y / y ∈ K⟮y⟯ := base_le K K⟮y⟯ hy
  have hm := mul_mem hy' (mem_adjoin_simple_self K y)
  rw [div_mul_cancel₀ _ hz] at hm
  exact algebraic_of_mem (K := K⟮y⟯.toSubfield) hm

end Phase
end Stiefel
