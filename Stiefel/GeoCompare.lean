import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Scalar comparison of two constant-speed curves

The derivative of a boundary term plus a nonnegative error is bounded
by the difference in squared speeds. Equality forces the error to vanish
at every interior point, without any continuity hypothesis on the error.
-/

namespace Stiefel.Active
open Set Filter
open scoped Topology

theorem compare_constant_speed {L M : ℝ} {f e : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivAt f d t ∧ 0 ≤ e t ∧ d + e t ≤ M - L) :
    L ≤ M ∧ (M = L → ∀ t ∈ Ioo (0 : ℝ) 1, e t = 0) := by
  let g := fun t : ℝ => t * (M - L) - f t
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (deriv g t) t ∧ e t ≤ deriv g t ∧ 0 ≤ deriv g t := by
    obtain ⟨d, df, he, hle⟩ := hd t ht
    have dg : HasDerivAt g (M - L - d) t := by
      simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (M - L)).sub df
    rw [dg.deriv]
    exact ⟨dg, by linarith, by linarith⟩
  have hm : MonotoneOn g (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hg t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t (interior_subset ht)).2.2)
  have g0 : g 0 = 0 := by simp [g, h0]
  have g1 : g 1 = M - L := by simp [g, h1]
  have a : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have b : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  constructor
  · have h := hm a b zero_le_one
    linarith
  intro heq t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hz : g =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hL := hm a hs hs.1
    have hR := hm hs b hs.2
    linarith
  have hdt : deriv g t = 0 := hz.deriv_eq.trans (deriv_const t 0)
  exact le_antisymm ((hg t ht').2.1.trans hdt.le) (hd t ht').choose_spec.2.1

end Stiefel.Active
