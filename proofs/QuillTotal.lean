/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Combining the three branches of the word count.
-/
import QuillMid
open PaperII QuillCircle QuillGaps QuillMarks QuillCount QuillUpper QuillLow QuillMid

namespace QuillTotal

/-! ## 1. The complete count -/

/-- **Good gap lists.** For n ≥ 1 and t ≥ 2. -/
theorem good_total (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countGood n t = upperSum n t + lowFormula n t + midFormula n t := by
  rw [split, upper_count, low_count n t hn ht, mid_count n t hn ht]
  rfl

/-- **Robust words.** For n ≥ 1 and t ≥ 2, the binary words of length n that keep at least t runs
after any deletion of at most two letters. -/
theorem robust_total (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countRobust n t = 2 * (upperSum n t + lowFormula n t + midFormula n t) := by
  rw [card_identity n t hn ht, good_total n t hn ht]

/-! ## 2. Fully expanded -/

/-- **Good gap lists, every binomial written out**, with b = t + 2 written as t + 2. -/
theorem good_expanded (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countGood n t =
      sumBelow (fun i => if i + t + 4 ≤ n then choose (n - 1) i else 0) n
      + (choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1))
      + (choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 1)
          + n * choose (n - (t + 2)) t) := by
  rw [good_total n t hn ht]
  unfold upperSum lowFormula midFormula
  rw [show t + 2 - 1 = t + 1 by omega]

/-- **Robust words, every binomial written out.** -/
theorem robust_expanded (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countRobust n t = 2 * (
      sumBelow (fun i => if i + t + 4 ≤ n then choose (n - 1) i else 0) n
      + (choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1))
      + (choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 1)
          + n * choose (n - (t + 2)) t)) := by
  rw [card_identity n t hn ht, good_expanded n t hn ht]

/-- The upper sum over i = 0, ..., n − t − 4 (empty when n < t + 4). -/
theorem upperSum_range (n t : Nat) : upperSum n t = sumBelow (choose (n - 1)) (n - (t + 3)) := by
  rw [← upper_count, upper_count_range]

/-- **Good gap lists, expanded, upper sum by its range.** -/
theorem good_expanded_range (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countGood n t =
      sumBelow (choose (n - 1)) (n - (t + 3))
      + (choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1))
      + (choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 1)
          + n * choose (n - (t + 2)) t) := by
  rw [good_total n t hn ht, upperSum_range]
  unfold lowFormula midFormula
  rw [show t + 2 - 1 = t + 1 by omega]

/-- **Robust words, expanded, upper sum by its range.** -/
theorem robust_expanded_range (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countRobust n t = 2 * (
      sumBelow (choose (n - 1)) (n - (t + 3))
      + (choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1))
      + (choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 1)
          + n * choose (n - (t + 2)) t)) := by
  rw [card_identity n t hn ht, good_expanded_range n t hn ht]

/-! ## 3. The worked example n = 15, t = 5 -/

theorem upperSum_15_5 : upperSum 15 5 = 6476 := by decide
theorem lowFormula_15_5 : lowFormula 15 5 = 3 := by decide
theorem midFormula_15_5 : midFormula 15 5 = 855 := by decide

/-- **The worked example.** n = 15, t = 5 (b = 7): the upper sum is C(14,0) + ... + C(14,6) =
6476, the Low formula C(5,5) + 2 C(4,4) = 3, the Middle formula C(8,7) + C(7,6) + 15 C(8,5) =
8 + 7 + 840 = 855; in all 7334 good gap lists and 14668 robust words. -/
theorem worked_15_5 :
    countUpper 15 5 = 6476 ∧ countLow 15 5 = 3 ∧ countMid 15 5 = 855 ∧
      countGood 15 5 = 7334 ∧ countRobust 15 5 = 14668 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [upper_count, upperSum_15_5]
  · rw [low_count 15 5 (by omega) (by omega)]; decide
  · rw [mid_count 15 5 (by omega) (by omega)]; decide
  · rw [good_total 15 5 (by omega) (by omega), upperSum_15_5, lowFormula_15_5, midFormula_15_5]
  · rw [robust_total 15 5 (by omega) (by omega), upperSum_15_5, lowFormula_15_5, midFormula_15_5]

/-- The pieces of the example, term by term. -/
theorem worked_15_5_terms :
    choose 14 0 + choose 14 1 + choose 14 2 + choose 14 3 + choose 14 4 + choose 14 5 +
      choose 14 6 = 6476 ∧
    choose 5 5 = 1 ∧ choose 4 4 = 1 ∧
    choose 8 7 = 8 ∧ choose 7 6 = 7 ∧ choose 8 5 = 56 ∧ 15 * 56 = 840 ∧
    6476 + 3 + 855 = 7334 ∧ 2 * 7334 = 14668 := by decide

/-! ## 4. More values (by `decide`; the brute-force word counts in check_total.py agree) -/

example : 2 * (upperSum 8 2 + lowFormula 8 2 + midFormula 8 2) = 182 := by decide
example : 2 * (upperSum 10 3 + lowFormula 10 3 + midFormula 10 3) = 484 := by decide
example : 2 * (upperSum 12 4 + lowFormula 12 4 + midFormula 12 4) = 1494 := by decide
example : 2 * (upperSum 14 5 + lowFormula 14 5 + midFormula 14 5) = 5352 := by decide
example : 2 * (upperSum 15 6 + lowFormula 15 6 + midFormula 15 6) = 7156 := by decide

end QuillTotal

#print axioms QuillTotal.good_total
#print axioms QuillTotal.robust_total
#print axioms QuillTotal.good_expanded
#print axioms QuillTotal.robust_expanded
#print axioms QuillTotal.upperSum_range
#print axioms QuillTotal.good_expanded_range
#print axioms QuillTotal.robust_expanded_range
#print axioms QuillTotal.upperSum_15_5
#print axioms QuillTotal.lowFormula_15_5
#print axioms QuillTotal.midFormula_15_5
#print axioms QuillTotal.worked_15_5
#print axioms QuillTotal.worked_15_5_terms
