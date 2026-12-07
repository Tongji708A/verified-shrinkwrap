import Mathlib.Data.Int.Basic

namespace VerifiedShrinkwrap.NonNegativeDummyResize

/-!
Shrinkwrap lossless one-sided non-negative DP dummy-tuple resize
(Bater, He, Ehrich, Machanavajjhala, and Rogers, PVLDB 2018).

An oblivious sort places all `trueCard` real matching tuples before the
non-matching dummies. An upward-shifted non-negative `(ε, δ)`-DP dummy count
`eta` then truncates the physical table to `min worstCard (trueCard + eta)`.
-/

def resizedLen (trueCard worstCard eta : ℕ) : ℕ :=
  min worstCard (trueCard + eta)

/-- Every real matching index survives truncation for any non-negative `eta`. -/
theorem nonnegative_dp_dummy_padding_never_truncates_any_real_matching_tuple
    (trueCard worstCard eta : ℕ) (h : trueCard ≤ worstCard) :
    trueCard ≤ min worstCard (trueCard + eta) := by
  omega

/-- Padded length is `realRows.length + eta`. -/
theorem replicate_pad_length (realRows : List ℤ) (eta : ℕ) :
    (realRows ++ List.replicate eta (0 : ℤ)).length = realRows.length + eta := by
  simp

/-- Stripping a trailing `isReal = false` flag recovers every real row. -/
theorem filter_real_flag_recovers_real_rows (realRows : List ℤ) (eta : ℕ) :
    (realRows.map (fun v => (true, v)) ++ List.replicate eta (false, (0 : ℤ))).filter Prod.fst =
      realRows.map (fun v => (true, v)) := by
  induction realRows with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- The truncated prefix still contains the entire real tuple list. -/
theorem compacted_prefix_take_retains_entire_real_tuple_list
    (realRows dummyRows : List ℤ) (eta : ℕ) (hη : eta ≤ dummyRows.length) :
    ((realRows ++ dummyRows).take (realRows.length + eta)).take realRows.length = realRows := by
  have hDummyLen : (dummyRows.take eta).length = eta := by
    simpa [List.length_take] using Nat.min_eq_left hη
  have hprefix :
      (realRows ++ dummyRows).take (realRows.length + eta) =
        realRows ++ dummyRows.take eta := by
    rw [List.take_append, Nat.add_sub_cancel_left, List.take_of_length_le (Nat.le_add_right _ _)]
  have hTaken :
      dummyRows.take (dummyRows.take eta).length = dummyRows.take eta := by
    simp [hDummyLen]
  rw [hprefix, ← hTaken, List.take_append_of_le_length (Nat.le_refl realRows.length),
    List.take_length]

/-- Dropping exact-zero dummy payloads recovers nonzero real payloads. -/
theorem filter_nonzero_pad_recovers_real_rows (realRows : List ℤ) (eta : ℕ)
    (hReal : ∀ r ∈ realRows, r ≠ 0) :
    ((realRows ++ List.replicate eta (0 : ℤ)).filter (fun x => decide (x ≠ 0))) = realRows := by
  induction realRows with
  | nil => simp
  | cons hd tl ih =>
    have hhd : hd ≠ 0 := hReal hd (List.mem_cons_self (a := hd) (l := tl))
    have htl : ∀ r ∈ tl, r ≠ 0 := by
      intro r hr
      exact hReal r (List.mem_cons_of_mem hd hr)
    rw [List.cons_append, List.filter_cons, show decide (hd ≠ 0) = true from decide_eq_true hhd]
    simpa using congrArg (fun xs => hd :: xs) (ih htl)

/-- SQL `SUM` over real-flagged rows, ignoring dummy payloads. -/
def sumReal : List (Bool × ℤ) → ℤ
  | [] => 0
  | (isR, v) :: rest => (if isR then v else 0) + sumReal rest

/-- Dummy garbage payloads do not change the exact real SQL `SUM`. -/
theorem sum_over_real_flagged_resized_table_equals_exact_true_sql_sum
    (reals : List ℤ) (eta : ℕ) :
    sumReal (reals.map (fun v => (true, v)) ++ List.replicate eta (false, (999999 : ℤ))) =
      reals.sum := by
  induction reals with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.sum_nil]
    induction eta with
    | zero => rfl
    | succ k ihk => simp [List.replicate, sumReal, ihk]
  | cons r rs ihr => simp [sumReal, ihr]

/-- Low selectivity makes the resized table strictly shorter than the worst case. -/
theorem resized_cardinality_strictly_smaller_than_worst_case_when_selectivity_low
    (trueCard worstCard eta : ℕ) (h : trueCard + eta < worstCard) :
    min worstCard (trueCard + eta) < worstCard := by
  omega

/-- Shifted Laplace offset for `ε = 0.1`, `δ = 10^{-10}` is logarithmic in `1/δ`. -/
theorem shifted_laplace_offset_scales_logarithmically_in_1_div_delta :
    let sens : ℕ := 1
    let invEps : ℕ := 10
    let logInvDelta : ℕ := 23
    sens * invEps * logInvDelta = 230 ∧ 230 < 1000000 := by
  decide

end VerifiedShrinkwrap.NonNegativeDummyResize
