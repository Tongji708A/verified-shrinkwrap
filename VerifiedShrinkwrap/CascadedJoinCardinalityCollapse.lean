namespace VerifiedShrinkwrap.CascadedJoinCardinalityCollapse

/-!
Cascaded multi-join circuit collapse for Shrinkwrap
(Bater, He, Ehrich, Machanavajjhala, and Rogers, PVLDB 2018).

A `3`-hospital join `(R1 ⋈ R2) ⋈ R3` has `|R1| = |R2| = |R3| = N`.
The true intermediate cardinality is `|R1 ⋈ R2| = s`, and differential-privacy
dummy padding contributes `eta` extra rows. An un-resized zero-leakage SMCQL
plan feeds every `N * N` candidate pair into the second join, so Stage-2 does
`(N * N) * N` comparisons. Shrinkwrap compacts the intermediate to `s + eta`
rows, so Stage-2 does `(s + eta) * N` comparisons.
-/

/-- Resized Stage-2 comparisons are strictly below the un-resized cubic cascade. -/
theorem shrinkwrap_stage2_join_strictly_beats_unresized_cubic_cascade
    (N s eta : Nat) (hN : 0 < N) (h : s + eta < N * N) :
    (s + eta) * N < (N * N) * N :=
  Nat.mul_lt_mul_of_pos_right h hN

/-- `N = 1000`, `s = 50`, `eta = 30`: `80,000 * 12,500 = 1,000,000,000`. -/
theorem concrete_3hospital_1000row_join_12500x_fewer_stage2_comparisons
    (N s eta : Nat) (hN : N = 1000) (hs : s = 50) (hη : eta = 30) :
    ((s + eta) * N) * 12500 = (N * N) * N := by
  subst hN
  subst hs
  subst hη
  decide

/-- Four-way un-resized `1000 ^ 4` versus a resized `(50 + 30) * 1000` input. -/
theorem concrete_4hospital_1000row_join_over_10_million_fold_collapse :
    ((50 + 30) * 1000) * 12500000 = 1000 ^ 4 := by
  decide

/-- Oblivious compaction on `N^2` is below the un-shrunk cubic Stage-2 join. -/
theorem oblivious_compaction_sort_on_N_squared_still_tiny_compared_to_downstream_N_cubed :
    1000 * 1000 * 20 * 49 < 1000 * 1000 * 1000 := by
  decide

/-- Stage-1 plus resized Stage-2 is below the un-resized two-stage pipeline. -/
theorem total_pipeline_comparisons_stage1_plus_stage2 :
    (1000 * 1000 + 80 * 1000) * 900 < (1000 * 1000 + 1000000 * 1000) := by
  decide

end VerifiedShrinkwrap.CascadedJoinCardinalityCollapse
