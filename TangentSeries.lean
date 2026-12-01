import TangentBounds
import OAI.NumberTheory.PiExponent.Main

/-!
# A direct formalization of the tangent series at integer arguments

Source of the arithmetic theorem: OpenAI, *The irrationality exponent of pi is 2*,
revision 3344da59991ed94f9ba711217b29c1d760badfa6 of https://github.com/openai/math.
Prior proof of absolute convergence via generalized Flint–Hills: https://math.stackexchange.com/a/5151538.
The direct pole-spacing argument and quantitative tail bound are in TangentBounds.
-/

open Filter Finset
open scoped BigOperators Topology

namespace TangentSeries

private lemma arithmetic : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ArithmeticInput c := by
  obtain ⟨c, hc, hc₁, h⟩ := OAI.PiExponent.uniform_pi_distance_of_eventual_lower_bound
    OAI.PiExponent.pi_eventual_lower_bound (ν := 5/2) (by norm_num)
  refine ⟨c, hc, hc₁, ?_⟩
  intro b hb a
  have hx := (h b hb).trans (OAI.PiExponent.integerDistance_le _ a)
  rw [show (1 - 5/2 : ℝ) = -(3/2) by norm_num, Real.rpow_neg (Nat.cast_nonneg b)] at hx
  change c ≤ _ * ((b : ℝ) ^ (3/2 : ℝ))
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hb) _)).mp
    (by simpa only [div_eq_mul_inv] using hx)

/-- The absolute tail from any positive N is O(1/√N), for a single constant C. -/
theorem absolute_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      Summable (fun j : ℕ => |Real.tan (↑(N+j) : ℝ)| / (↑(N+j) : ℝ)^2) ∧
      (∑' j : ℕ, |Real.tan (↑(N+j) : ℝ)| / (↑(N+j) : ℝ)^2) ≤ C / Real.sqrt N := by
  obtain ⟨c, hc, hc₁, ha⟩ := arithmetic
  exact tail_of_arithmetic hc hc₁ ha

theorem absolute_summable : Summable (fun n : ℕ => |Real.tan n| / (n : ℝ)^2) := by
  obtain ⟨_, _, h⟩ := absolute_tail
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.add_comm 1] using (h 1 (by decide)).1

/-- The exact partial-sum formulation used in Mathematics Stack Exchange question 470527. -/
theorem partial_sums_converge :
    ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, Real.tan n / (n : ℝ)^2)
      atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun n => Real.tan n / (n : ℝ)^2
  have h : Summable f := Summable.of_norm_bounded absolute_summable (by
    intro n
    simp [f, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))])
  refine ⟨∑' n, f n, ?_⟩
  have hlim := h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have heq (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ range (N+1), f n := by
    induction N with
    | zero => simp [f]
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N+1), ih, Finset.sum_range_succ (n := N+1)]
  simpa only [Function.comp_def, ← heq] using hlim

end TangentSeries
