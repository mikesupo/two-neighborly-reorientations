/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Counting the words that pass the Hamming ball test.
-/
import QuillBall
open PaperII QuillCircle QuillCount QuillUpper QuillLow QuillMid QuillTotal QuillBall

namespace QuillBallCount

/-! ## 1. The condition and its count -/

/-- The radius-two Hamming-ball run condition on a word z of length n. -/
def BallCond (n r : Nat) (z : Word) : Prop :=
  ∀ w : Word, w.length = n → ham w z ≤ 2 → runs w ≤ r

open Classical in
/-- The number of words z of length n satisfying the condition. -/
noncomputable def countBall (n r : Nat) : Nat :=
  ((allWords n).filter (fun z => decide (BallCond n r z))).length

theorem countBall_cnt (n r : Nat) : countBall n r = cnt (BallCond n r) (allWords n) := rfl

theorem countRobust_cnt (n t : Nat) :
    countRobust n t = cnt (fun w => Robust w t 2) (allWords n) := rfl

/-! ## 2. The alternating XOR bijection on the words of length n -/

/-- The map sends words of length n to words of length n. -/
theorem xor_maps (b : Bool) (n : Nat) (z : Word) (hz : z ∈ allWords n) :
    wxor z (alt b n) ∈ allWords n :=
  (mem_allWords n _).mpr (alt_xor_length b n z ((mem_allWords n z).mp hz))

/-- It is its own inverse there, so it is a bijection of the words of length n onto themselves. -/
theorem xor_back (b : Bool) (n : Nat) (z : Word) (hz : z ∈ allWords n) :
    wxor (wxor z (alt b n)) (alt b n) = z :=
  alt_invol b n z ((mem_allWords n z).mp hz)

/-- **Counts are unchanged by the bijection.** For any property P, the words of length n whose
image satisfies P are as many as the words of length n that satisfy P. -/
theorem xor_perm_count (b : Bool) (n : Nat) (P : Word → Prop) :
    cnt (fun z => P (wxor z (alt b n))) (allWords n) = cnt P (allWords n) := by
  rw [← cnt_map P (fun z => wxor z (alt b n)) (allWords n)]
  unfold cnt
  apply same_length
  · apply List.Nodup.sublist List.filter_sublist
    apply nodup_map_on _ _ _ (nodup_allWords n)
    intro x hx y hy e
    rw [← xor_back b n x hx, ← xor_back b n y hy]
    exact congrArg (fun u => wxor u (alt b n)) e
  · exact List.Nodup.sublist List.filter_sublist (nodup_allWords n)
  · intro x
    simp only [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      exact ⟨xor_maps b n z hz, hp⟩
    · rintro ⟨hx, hp⟩
      exact ⟨⟨wxor x (alt b n), xor_maps b n x hx, xor_back b n x hx⟩, hp⟩

/-! ## 3. The count -/

/-- **Either alternating word.** For 5 ≤ r < n and b either sign, the words z meeting the
condition are counted by the words z whose XOR with alt b n is robust. -/
theorem ball_count_sign (n r : Nat) (b : Bool) (h5 : 5 ≤ r) (hrn : r < n) :
    countBall n r = cnt (fun z => Robust (wxor z (alt b n)) (n + 1 - r) 2) (allWords n) := by
  rw [countBall_cnt]
  exact cnt_congr _ _ _ (fun z hz => translation n r b z h5 hrn ((mem_allWords n z).mp hz))

/-- **Through the bijection.** For 5 ≤ r < n, countBall n r = countRobust n (n + 1 − r). -/
theorem ball_robust_count (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countBall n r = countRobust n (n + 1 - r) := by
  rw [ball_count_sign n r false h5 hrn, countRobust_cnt]
  exact xor_perm_count false n (fun w => Robust w (n + 1 - r) 2)

/-- **The count (Lean 11).** For 5 ≤ r < n and t = n + 1 − r. -/
theorem ball_count (n r t : Nat) (h5 : 5 ≤ r) (hrn : r < n) (ht : t = n + 1 - r) :
    countBall n r = 2 * (upperSum n t + lowFormula n t + midFormula n t) := by
  rw [ball_robust_count n r h5 hrn, ← ht]
  exact robust_total n t (by omega) (by omega)

/-- **Expanded, in t = n + 1 − r.** -/
theorem ball_expanded (n r t : Nat) (h5 : 5 ≤ r) (hrn : r < n) (ht : t = n + 1 - r) :
    countBall n r = 2 * (
      sumBelow (fun i => if i + t + 4 ≤ n then choose (n - 1) i else 0) n
      + (choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1))
      + (choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 1)
          + n * choose (n - (t + 2)) t)) := by
  rw [ball_robust_count n r h5 hrn, ← ht]
  exact robust_expanded n t (by omega) (by omega)

/-- **Expanded, in r alone.** For 5 ≤ r < n:
countBall n r = 2 · ( Σ_{i + 5 ≤ r} C(n−1, i) + C(2r−n−2, n+1−r) + 2 C(2r−n−3, n−r)
                      + C(r−3, n+3−r) + C(r−4, n+2−r) + n C(r−3, n+1−r) ),
with truncated subtraction (a binomial with a truncated top below its bottom is 0). -/
theorem ball_expanded_r (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countBall n r = 2 * (
      sumBelow (fun i => if i + 5 ≤ r then choose (n - 1) i else 0) n
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [ball_expanded n r (n + 1 - r) h5 hrn rfl]
  rw [sumBelow_congr (fun i => if i + (n + 1 - r) + 4 ≤ n then choose (n - 1) i else 0)
      (fun i => if i + 5 ≤ r then choose (n - 1) i else 0) n
      (fun i _ => by
        dsimp only
        by_cases h : i + 5 ≤ r
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h])]
  rw [show n - 2 * (n + 1 - r) = 2 * r - (n + 2) by omega,
    show 2 * r - (n + 2) - 1 = 2 * r - (n + 3) by omega,
    show n + 1 - r - 1 = n - r by omega,
    show n - (n + 1 - r + 2) = r - 3 by omega,
    show r - 3 - 1 = r - 4 by omega,
    show n + 1 - r + 2 = n + 3 - r by omega,
    show n + 1 - r + 1 = n + 2 - r by omega]

/-- **Expanded, in r, with the first sum by its range** i = 0, ..., r − 5. -/
theorem ball_expanded_r_range (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countBall n r = 2 * (
      sumBelow (choose (n - 1)) (r - 4)
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [ball_robust_count n r h5 hrn,
    robust_expanded_range n (n + 1 - r) (by omega) (by omega)]
  rw [show n - (n + 1 - r + 3) = r - 4 by omega,
    show n - 2 * (n + 1 - r) = 2 * r - (n + 2) by omega,
    show 2 * r - (n + 2) - 1 = 2 * r - (n + 3) by omega,
    show n + 1 - r - 1 = n - r by omega,
    show n - (n + 1 - r + 2) = r - 3 by omega,
    show r - 3 - 1 = r - 4 by omega,
    show n + 1 - r + 2 = n + 3 - r by omega,
    show n + 1 - r + 1 = n + 2 - r by omega]

/-! ## 4. The worked example n = 15, r = 11 (t = 5) -/

/-- **The worked example.** 14668 words of length 15 have every word within Hamming distance two
with at most 11 runs. -/
theorem worked_15_11 :
    15 + 1 - 11 = 5 ∧ countBall 15 11 = countRobust 15 5 ∧ countBall 15 11 = 14668 := by
  have h : countBall 15 11 = countRobust 15 5 := ball_robust_count 15 11 (by omega) (by omega)
  exact ⟨rfl, h, h.trans worked_15_5.2.2.2.2⟩

/-- The r-form terms at n = 15, r = 11. -/
theorem worked_15_11_terms :
    sumBelow (fun i => if i + 5 ≤ 11 then choose 14 i else 0) 15 = 6476 ∧
    choose (2 * 11 - (15 + 2)) (15 + 1 - 11) = 1 ∧ choose (2 * 11 - (15 + 3)) (15 - 11) = 1 ∧
    choose (11 - 3) (15 + 3 - 11) = 8 ∧ choose (11 - 4) (15 + 2 - 11) = 7 ∧
    15 * choose (11 - 3) (15 + 1 - 11) = 840 ∧
    2 * (6476 + (1 + 2 * 1) + (8 + 7 + 840)) = 14668 := by decide

/-- The worked example read off the expanded r-form. -/
theorem worked_15_11_expanded : countBall 15 11 = 14668 := by
  rw [ball_expanded_r 15 11 (by omega) (by omega)]
  decide

/-! ## 5. More values of the r-form (by `decide`; check_ballcount.py counts the words) -/

example : 2 * (sumBelow (fun i => if i + 5 ≤ 5 then choose 5 i else 0) 6
    + (choose (2 * 5 - (6 + 2)) (6 + 1 - 5) + 2 * choose (2 * 5 - (6 + 3)) (6 - 5))
    + (choose (5 - 3) (6 + 3 - 5) + choose (5 - 4) (6 + 2 - 5) + 6 * choose (5 - 3) (6 + 1 - 5)))
    = 20 := by decide
example : 2 * (sumBelow (fun i => if i + 5 ≤ 7 then choose 9 i else 0) 10
    + (choose (2 * 7 - (10 + 2)) (10 + 1 - 7) + 2 * choose (2 * 7 - (10 + 3)) (10 - 7))
    + (choose (7 - 3) (10 + 3 - 7) + choose (7 - 4) (10 + 2 - 7) + 10 * choose (7 - 3) (10 + 1 - 7)))
    = 112 := by decide
example : 2 * (sumBelow (fun i => if i + 5 ≤ 9 then choose 11 i else 0) 12
    + (choose (2 * 9 - (12 + 2)) (12 + 1 - 9) + 2 * choose (2 * 9 - (12 + 3)) (12 - 9))
    + (choose (9 - 3) (12 + 3 - 9) + choose (9 - 4) (12 + 2 - 9) + 12 * choose (9 - 3) (12 + 1 - 9)))
    = 1494 := by decide

end QuillBallCount

#print axioms QuillBallCount.xor_perm_count
#print axioms QuillBallCount.ball_count_sign
#print axioms QuillBallCount.ball_robust_count
#print axioms QuillBallCount.ball_count
#print axioms QuillBallCount.ball_expanded
#print axioms QuillBallCount.ball_expanded_r
#print axioms QuillBallCount.ball_expanded_r_range
#print axioms QuillBallCount.worked_15_11
#print axioms QuillBallCount.worked_15_11_terms
#print axioms QuillBallCount.worked_15_11_expanded
