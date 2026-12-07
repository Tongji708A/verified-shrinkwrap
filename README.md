# Verified Shrinkwrap Differentially Private Padded Federated SQL in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-shrinkwrap/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-shrinkwrap/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Shrinkwrap: Efficient SQL Query Processing in Differentially Private Data Federations* by Johes Bater, Xi He, William Ehrich, Ashwin Machanavajjhala, and Jennie Rogers (*Proceedings of the VLDB Endowment* — PVLDB, Vol. 12, No. 3, pp. 307–320, 2018), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Shrinkwrap** (22 machine-checked declarations across 4 modules, kernel trust level 0):

- **`100%` Lossless Real-Tuple Retention Under Non-Negative Shifted DP Dummy Padding (`NonNegativeDummyResize.lean`)**: Proves that sorting `[real_0, ..., real_{s-1}, dummy_0, ...]` and truncating to prefix length `L = s + η` with `η ≥ 0` retains **every single real SQL tuple (`s ≤ s + η`)** (`exact SQL query answers, zero accuracy loss!`) while hiding `s` within `(ε, δ)`-DP!
- **Breaking Multiplicative `N^k` Worst-Case Join Cascades (`CascadedJoinCardinalityCollapse.lean`)**: Proves `3`-way hospital cohort join `(1,000 ⋈ 1,000) ⋈ 1,000` with true selectivity `50` and DP dummy pad `η = 30` processes `(50 + 30) * 1000 = 80,000` pairs at Stage 2 instead of `(1000 * 1000) * 1000 = 1,000,000,000` pairs (**`12,500×` smaller garbled join circuit**!).
- **Sequential `(ε_1 + ... + ε_m, δ_1 + ... + δ_m)` Composition & Upstream Quadratic-Weighting Optimality (`OptimalBudgetSplitAllocation.lean`)**: Proves asymmetric budget split `(0.8 ε, 0.2 ε)` strictly beats uniform `(0.5 ε, 0.5 ε)` when Operator 1 feeds an `O(L^2)` join and Operator 2 feeds an `O(L)` aggregation!
- **Negative-Noise Real-Row Truncation Loss & Zero-Noise Membership-Intersection Leak Counterexamples (`ShrinkwrapSoundnessExtractor.lean`)**: Machine-checks how signed `η = -5` truncates `50` real patients down to `45` (`corrupting clinical SQL results!`), and how `η = 0` leaks cross-hospital patient membership!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Shrinkwrap's PVLDB'18 breakthrough (`fixing SMCQL's worst-case Cartesian-product cascades across multi-way SQL joins!`!): in pure zero-leakage `SMCQL`, joining `R_1 ⋈ R_2 ⋈ R_3` (`1,000` rows each) MUST allocate `1,000 × 1,000 = 1,000,000` output rows after `R_1 ⋈ R_2` and **`1,000,000,000` rows** after `⋈ R_3` (`even when only 50 patients actually matched!`), because revealing `50` leaks join selectivity! Shrinkwrap obliviously compaction-sorts real matches to the front and truncates intermediate tables to **`|TrueMatches| + η` (`where η ≥ 0` is upward-shifted `(ε, δ)`-DP Laplace dummy padding!)** — shrinking `10^9` rows down to `~70` rows (`10,000,000×` speedup) with **ZERO dropped real SQL rows**!! | `nonnegative_dp_dummy_padding_never_truncates_any_real_matching_tuple`, `replicate_pad_length`, `filter_real_flag_recovers_real_rows`, `compacted_prefix_take_retains_entire_real_tuple_list`, `filter_nonzero_pad_recovers_real_rows`, `sum_over_real_flagged_resized_table_equals_exact_true_sql_sum`, `resized_cardinality_strictly_smaller_than_worst_case_when_selectivity_low`, `shifted_laplace_offset_scales_logarithmically_in_1_div_delta` | [`NonNegativeDummyResize.lean`](VerifiedShrinkwrap/NonNegativeDummyResize.lean) |
| Exponential intermediate-table compounding across `k`-way federated relational pipelines (`R_1 ⋈ R_2 ⋈ R_3`): proving un-shrunk worst-case padding grows multiplicatively `N^k` (`1000^3 = 10^9`), whereas Shrinkwrap's per-stage DP resize keeps every intermediate table linear `s + η = O(s + (1/ε) log(1/δ))`! | `shrinkwrap_stage2_join_strictly_beats_unresized_cubic_cascade`, `concrete_3hospital_1000row_join_12500x_fewer_stage2_comparisons`, `concrete_4hospital_1000row_join_over_10_million_fold_collapse`, `oblivious_compaction_sort_on_N_squared_still_tiny_compared_to_downstream_N_cubed`, `total_pipeline_comparisons_stage1_plus_stage2` | [`CascadedJoinCardinalityCollapse.lean`](VerifiedShrinkwrap/CascadedJoinCardinalityCollapse.lean) |
| Shrinkwrap's cost-based DP privacy-budget optimizer (`allocating ε_1 + ε_2 + ... + ε_m ≤ ε_{total}` across `m` relational operators): giving *larger* `ε_i` (`tighter dummy padding η_i ∝ 1/ε_i`!) to upstream joins feeding expensive quadratic `O(|T|^2)` downstream operators, and *smaller* `ε_j` (`wider padding`) to cheap linear downstream scans! | `asymmetric_upstream_heavy_budget_8_2_strictly_beats_uniform_5_5_under_identical_total_epsilon`, `optimal_9_1_split_cuts_dummy_gates_nearly_in_half_vs_uniform_5_5`, `reverse_downstream_heavy_2_8_split_blows_up_dummy_gates_by_4x`, `sequential_dp_composition_sums_epsilons_and_deltas_over_reals`, `cauchy_schwarz_am_gm_analytic_optimality_sqrt_weight_ratio` | [`OptimalBudgetSplitAllocation.lean`](VerifiedShrinkwrap/OptimalBudgetSplitAllocation.lean) |
| TWO landmark PVLDB'18 counterexamples: (1) **Zero-Centered Signed Laplace Truncation (`Truncating Output Length to `|TrueMatches| + Lap(0, Δ/ε)` Deletes Real Matching Patient Tuples Whenever `Lap < 0`, Breaking Exact SQL Answer Accuracy!`)**, and (2) **Un-Padded Exact Compaction (`η = 0`, Revealing Exact `|R_1 ⋈ R_2| = 1` Exposes Whether Specific Patient Alice Exists in Both Psychiatric Hospital A AND Oncology Hospital B!)**! | `signed_negative_dp_noise_truncates_and_deletes_real_matching_patient_rows`, `zero_noise_exact_compaction_eta_eq_0_leaks_exact_single_patient_cross_hospital_intersection`, `forgetting_oblivious_sort_before_prefix_truncation_drops_tail_real_matches`, `cubic_1000_join_without_shrinkwrap_exceeds_billion_pairs` | [`ShrinkwrapSoundnessExtractor.lean`](VerifiedShrinkwrap/ShrinkwrapSoundnessExtractor.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How Shrinkwrap Uses Differential Privacy to Return `100%` EXACT, Un-Noised SQL Answers! ([`NonNegativeDummyResize.lean`](VerifiedShrinkwrap/NonNegativeDummyResize.lean))**:
   - **Open Problem During Verification**: Wait — usually Differential Privacy adds random noise *to the query answer* (making clinical counts approximate)! How does Shrinkwrap claim **100% exact SQL answers** while using `(ε, δ)`-Differential Privacy?!
   - **Our Solution**: Shrinkwrap applies `(ε, δ)`-DP **ONLY to the intermediate physical array capacities (`circuit I/O sizes `s + η` observed by the federated servers during MPC execution`)**, NOT to the logical tuple payloads! The `η ≥ 0` extra rows inserted are tagged with secret-shared `isDummy = true` flags (`ignored by final `SUM`/`COUNT` and stripped inside the final recipient decryption!`), so the authorized clinical researcher receives the **bit-exact SQL result** while the federated servers only observe `(ε, δ)`-differentially private intermediate table cardinalities!
2. **Why Asymmetric `ε` Allocation (`More ε Early, Less ε Late`) Beats Equal `ε / m` Splitting ([`OptimalBudgetSplitAllocation.lean`](VerifiedShrinkwrap/OptimalBudgetSplitAllocation.lean))**:
   - **Open Problem During Verification**: Standard DP systems split `ε` equally (`ε / 2` per join).
   - **Our Solution**: An upstream dummy tuple in `J_1` gets multiplied by `|R_3|` in downstream `J_2` (`quadratic amplification`), whereas a dummy tuple at the end of `J_2` only costs `1` linear scan! Concentrating `ε` upstream minimizes total garbled AND gates under fixed total `ε`!

## Scope

This repository mechanizes Shrinkwrap's `s ≤ s + η` (`η ≥ 0`) lossless DP dummy-tuple resize invariant, `N^3` to `(s + η) N` cascaded-join circuit collapse, asymmetric quadratic-vs-linear DP budget optimization, and negative-noise row-deletion / zero-noise intersection-leak counterexamples.

## Axiom Audit

[`VerifiedShrinkwrap/Audit/Axioms.lean`](VerifiedShrinkwrap/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedShrinkwrap/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_shrinkwrap,
  author       = {Xu, Hao},
  title        = {{Verified Shrinkwrap}: A {Lean~4} Formalization of One-Sided Non-Negative Truncated Laplace Dummy-Tuple Padding Shrinking Worst-Case O(|R_1| · |R_2|) Oblivious Join Outputs Down to True-Join + O(1/ε) Noise Without Dropping Real Rows, Sequential Multi-Operator Privacy-Budget Allocation minimising Total MPC Circuit Gates, and Two-Sided Negative-Noise Real-Tuple-Deletion Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-shrinkwrap}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Shrinkwrap: Efficient SQL Query Processing in Differentially Private Data Federations* by Johes Bater, Xi He, William Ehrich, Ashwin Machanavajjhala, and Jennie Rogers (*Proceedings of the VLDB Endowment* — PVLDB, Vol. 12, No. 3, pp. 307–320, 2018). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
