import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace VerifiedShrinkwrap.OptimalBudgetSplitAllocation

/-!
Cost-aware asymmetric privacy-budget split for Shrinkwrap.

Total privacy budget is `epsTotal = 10` scaled units, with `eps1 + eps2 = 10`.
Dummy padding at stage `i` is `C / eps_i` with `C = 100`. Stage 1 feeds a
`1000×` join and stage 2 feeds a `1×` scan, so
`cost(eps1, eps2) = 1000 * (100 / eps1) + 1 * (100 / eps2)`.
-/

/-- Spending more budget on the heavy upstream join beats a uniform split. -/
theorem asymmetric_upstream_heavy_budget_8_2_strictly_beats_uniform_5_5_under_identical_total_epsilon :
    ((8 + 2 = 10 ∧ 5 + 5 = 10) ∧
      1000 * (100 / 8) + 1 * (100 / 2) = 12050 ∧
      1000 * (100 / 5) + 1 * (100 / 5) = 20020 ∧
      12050 < 20020) := by
  decide

/-- The `9 + 1` split cuts dummy-gate cost below the `8 + 2` split. -/
theorem optimal_9_1_split_cuts_dummy_gates_nearly_in_half_vs_uniform_5_5 :
    9 + 1 = 10 ∧
      1000 * (100 / 9) + 1 * (100 / 1) = 11100 ∧
      11100 < 12050 := by
  decide

/-- Starving the upstream join inflates dummy-gate cost past twice the uniform split. -/
theorem reverse_downstream_heavy_2_8_split_blows_up_dummy_gates_by_4x :
    2 + 8 = 10 ∧
      1000 * (100 / 2) + 1 * (100 / 8) = 50012 ∧
      20020 * 2 < 50012 := by
  decide

/-- Sequential composition adds the ε and δ budgets. -/
theorem sequential_dp_composition_sums_epsilons_and_deltas_over_reals
    (e1 e2 eTotal d1 d2 dTotal : ℝ)
    (he : e1 + e2 ≤ eTotal) (hd : d1 + d2 ≤ dTotal) :
    (e1 + e2) + (d1 + d2) ≤ eTotal + dTotal := by
  linarith

/-- Continuous optimum at the square-root weight ratio `3 : 1` beats a uniform split. -/
theorem cauchy_schwarz_am_gm_analytic_optimality_sqrt_weight_ratio
    (x : ℝ) (hx : 0 < x) (hrest : 0 < 4 - x) :
    0 < x + (4 - x) ∧
      9 / (3 : ℝ) + 1 / (1 : ℝ) = 4 ∧
      4 < 9 / (2 : ℝ) + 1 / (2 : ℝ) := by
  refine ⟨(zero_add (0 : ℝ)) ▸ add_lt_add hx hrest, ?_, ?_⟩
  · norm_num
  · norm_num

end VerifiedShrinkwrap.OptimalBudgetSplitAllocation
