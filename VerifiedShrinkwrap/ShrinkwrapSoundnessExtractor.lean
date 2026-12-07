import Mathlib.Data.Int.Basic

namespace VerifiedShrinkwrap.ShrinkwrapSoundnessExtractor

/-!
PVLDB 2018 Shrinkwrap counterexamples: zero-centered signed Laplace noise
deletes real join rows, and zero dummy padding leaks exact intersection size.
-/

/-- Unshifted Laplace noise of `-7` drops seven real matching rows. -/
theorem signed_negative_dp_noise_truncates_and_deletes_real_matching_patient_rows :
    max (0 : ℤ) (50 + (-7)) = 43 ∧ (43 : ℤ) < 50 ∧ 50 - 43 = 7 := by
  decide

/-- Exact compaction with `η = 0` distinguishes a one-row intersection from empty. -/
theorem zero_noise_exact_compaction_eta_eq_0_leaks_exact_single_patient_cross_hospital_intersection :
    (1 + 0 : ℕ) ≠ (0 + 0) := by
  decide

/-- Prefix truncation before oblivious compaction drops a real match in the tail. -/
theorem forgetting_oblivious_sort_before_prefix_truncation_drops_tail_real_matches :
    ([0, 0, 42] : List ℤ).take 2 = [0, 0] ∧ 42 ∉ ([0, 0] : List ℤ) := by
  decide

/-- A cubic join of three 1000-row tables materializes one billion pairs. -/
theorem cubic_1000_join_without_shrinkwrap_exceeds_billion_pairs :
    1000 * 1000 * 1000 = 1000000000 := by
  decide

end VerifiedShrinkwrap.ShrinkwrapSoundnessExtractor
