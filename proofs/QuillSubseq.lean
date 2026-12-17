/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Alternating subsequences and the Hamming ball test.
-/
import QuillBallCount
open PaperII QuillCircle QuillCount QuillUpper QuillLow QuillMid QuillTotal QuillBall
  QuillBallCount

namespace QuillSubseq

/-! ## 1. The subsequence condition -/

/-- Every length-(r + 1) subsequence of z differs from each alternating pattern of length r + 1
in at least three positions. -/
def SubCond (r : Nat) (z : Word) : Prop :=
  ∀ v : Word, v.Sublist z → v.length = r + 1 → ∀ b : Bool, 3 ≤ ham v (alt b (r + 1))

open Classical in
/-- The number of words z of length n with SubCond r z. -/
noncomputable def countSub (n r : Nat) : Nat :=
  ((allWords n).filter (fun z => decide (SubCond r z))).length

theorem countSub_cnt (n r : Nat) : countSub n r = cnt (SubCond r) (allWords n) := rfl

/-! ## 2. Runs and alternating subsequences -/

theorem seek_alt (c : Bool) : ∀ k : Nat, seek c (alt c k) = k
  | 0 => rfl
  | k + 1 => by
    have e : seek c (c :: alt (!c) k) = 1 + seek (!c) (alt (!c) k) := by simp [seek]
    show seek c (c :: alt (!c) k) = k + 1
    rw [e, seek_alt (!c) k]; omega

/-- The alternating pattern of length m has m runs. -/
theorem runs_alt_word (b : Bool) : ∀ m : Nat, runs (alt b m) = m
  | 0 => rfl
  | m + 1 => by
    show 1 + seek (!b) (alt (!b) m) = m + 1
    rw [seek_alt]; omega

theorem alt_of_seek (c : Bool) (k : Nat) : ∀ w : Word, k ≤ seek c w → (alt c k).Sublist w := by
  intro w
  induction w generalizing c k with
  | nil =>
    intro h
    have : k = 0 := by simp [seek] at h; omega
    subst this; exact List.Sublist.slnil
  | cons x w ih =>
    intro h
    by_cases hx : x = c
    · subst hx
      cases k with
      | zero => exact List.nil_sublist _
      | succ k =>
        have e : seek x (x :: w) = 1 + seek (!x) w := by simp [seek]
        rw [e] at h
        exact (ih (!x) k (by omega)).cons₂ x
    · simp only [seek, if_neg hx] at h
      exact (ih c k h).cons x

/-- Enough runs give an alternating subsequence of that length. -/
theorem alt_of_runs (m : Nat) (w : Word) (h : m ≤ runs w) : ∃ b : Bool, (alt b m).Sublist w := by
  cases m with
  | zero => exact ⟨false, List.nil_sublist _⟩
  | succ m =>
    cases w with
    | nil => simp [runs] at h
    | cons a w =>
      refine ⟨a, ?_⟩
      have h' : m ≤ seek (!a) w := by simp only [runs] at h; omega
      exact (alt_of_seek (!a) m w h').cons₂ a

theorem runs_iff_alt (m : Nat) (w : Word) : m ≤ runs w ↔ ∃ b : Bool, (alt b m).Sublist w := by
  constructor
  · exact alt_of_runs m w
  · rintro ⟨b, hb⟩
    have := runs_mono hb
    rw [runs_alt_word] at this
    exact this

/-! ## 3. Moving a subsequence between two words of one length -/

theorem ham_cons' (a b : Bool) (u v : Word) :
    ham (a :: u) (b :: v) = (if a = b then 0 else 1) + ham u v := rfl

/-- **Restriction.** A subsequence v of w, read at the same positions of z, gives a subsequence
of z of the same length, at Hamming distance at most ham z w from v. -/
theorem sub_restrict {v w : Word} (h : v.Sublist w) : ∀ z : Word, z.length = w.length →
    ∃ u : Word, u.Sublist z ∧ u.length = v.length ∧ ham u v ≤ ham z w := by
  induction h with
  | slnil =>
    intro z hz
    cases z with
    | nil => exact ⟨[], List.Sublist.slnil, rfl, Nat.zero_le _⟩
    | cons _ _ => simp at hz
  | @cons v w a _ ih =>
    intro z hz
    cases z with
    | nil => simp at hz
    | cons c z =>
      obtain ⟨u, hu, hl, hd⟩ := ih z (by simpa using hz)
      refine ⟨u, hu.cons c, hl, ?_⟩
      rw [ham_cons']; omega
  | @cons₂ v w a _ ih =>
    intro z hz
    cases z with
    | nil => simp at hz
    | cons c z =>
      obtain ⟨u, hu, hl, hd⟩ := ih z (by simpa using hz)
      refine ⟨c :: u, hu.cons₂ c, by simp [hl], ?_⟩
      rw [ham_cons', ham_cons']; omega

/-- **Extension.** A subsequence v of z and any p of the length of v give a word w of the length
of z that has p as a subsequence (at the positions of v) and ham w z ≤ ham p v. -/
theorem sub_extend {v z : Word} (h : v.Sublist z) : ∀ p : Word, p.length = v.length →
    ∃ w : Word, w.length = z.length ∧ p.Sublist w ∧ ham w z ≤ ham p v := by
  induction h with
  | slnil =>
    intro p hp
    cases p with
    | nil => exact ⟨[], rfl, List.Sublist.slnil, Nat.zero_le _⟩
    | cons _ _ => simp at hp
  | @cons v z a _ ih =>
    intro p hp
    obtain ⟨w, hw, hs, hd⟩ := ih p hp
    refine ⟨a :: w, by simp [hw], hs.cons a, ?_⟩
    rw [ham_cons', if_pos rfl]; omega
  | @cons₂ v z a _ ih =>
    intro p hp
    cases p with
    | nil => simp at hp
    | cons q p =>
      obtain ⟨w, hw, hs, hd⟩ := ih p (by simpa using hp)
      refine ⟨q :: w, by simp [hw], hs.cons₂ q, ?_⟩
      rw [ham_cons', ham_cons']; omega

/-! ## 4. The equivalence -/

/-- **The equivalence (Lean 12).** For a word z of length n, and any n and r: every word of
length n within Hamming distance two of z has at most r runs if and only if every subsequence of
z of length r + 1 differs from each alternating pattern of length r + 1 in at least three
positions. -/
theorem ball_iff_sub (n r : Nat) (z : Word) (hz : z.length = n) :
    BallCond n r z ↔ SubCond r z := by
  constructor
  · intro hb v hv hl b
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨w, hw, hs, hd⟩ := sub_extend hv (alt b (r + 1)) (by rw [QuillBall.alt_length, hl])
    have h1 := hb w (by rw [hw, hz]) (by rw [ham_comm] at hlt; omega)
    have h2 := runs_mono hs
    rw [runs_alt_word] at h2
    omega
  · intro hs w hw hd
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨b, hb⟩ := alt_of_runs (r + 1) w hlt
    obtain ⟨u, hu, hl, hdu⟩ := sub_restrict hb z (by rw [hz, hw])
    have h1 := hs u hu (by rw [hl, QuillBall.alt_length]) b
    rw [ham_comm z w] at hdu
    omega

/-- The same, with the Hamming bound written as "at most two" on the subsequence side. -/
theorem ball_iff_sub' (n r : Nat) (z : Word) (hz : z.length = n) :
    BallCond n r z ↔
      ¬ ∃ v : Word, v.Sublist z ∧ v.length = r + 1 ∧ ∃ b : Bool, ham v (alt b (r + 1)) ≤ 2 := by
  rw [ball_iff_sub n r z hz]
  constructor
  · rintro h ⟨v, hv, hl, b, hb⟩
    have := h v hv hl b
    omega
  · intro h v hv hl b
    apply Nat.le_of_not_lt
    intro hlt
    exact h ⟨v, hv, hl, b, by omega⟩

/-! ## 5. The count transferred -/

/-- **The counts agree**, for all n and r. -/
theorem sub_count_ball (n r : Nat) : countSub n r = countBall n r := by
  rw [countSub_cnt, countBall_cnt]
  exact cnt_congr _ _ _ (fun z hz => (ball_iff_sub n r z ((mem_allWords n z).mp hz)).symm)

/-- **The count.** For 5 ≤ r < n and t = n + 1 − r. -/
theorem sub_count (n r t : Nat) (h5 : 5 ≤ r) (hrn : r < n) (ht : t = n + 1 - r) :
    countSub n r = 2 * (upperSum n t + lowFormula n t + midFormula n t) := by
  rw [sub_count_ball]; exact ball_count n r t h5 hrn ht

theorem sub_robust_count (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countSub n r = countRobust n (n + 1 - r) := by
  rw [sub_count_ball]; exact ball_robust_count n r h5 hrn

/-- **Expanded, in t = n + 1 − r.** -/
theorem sub_expanded (n r t : Nat) (h5 : 5 ≤ r) (hrn : r < n) (ht : t = n + 1 - r) :
    countSub n r = 2 * (
      sumBelow (fun i => if i + t + 4 ≤ n then choose (n - 1) i else 0) n
      + (choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1))
      + (choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 1)
          + n * choose (n - (t + 2)) t)) := by
  rw [sub_count_ball]; exact ball_expanded n r t h5 hrn ht

/-- **Expanded, in r alone.** -/
theorem sub_expanded_r (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countSub n r = 2 * (
      sumBelow (fun i => if i + 5 ≤ r then choose (n - 1) i else 0) n
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [sub_count_ball]; exact ball_expanded_r n r h5 hrn

/-- **Expanded, in r, first sum by its range** i = 0, ..., r − 5. -/
theorem sub_expanded_r_range (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countSub n r = 2 * (
      sumBelow (choose (n - 1)) (r - 4)
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [sub_count_ball]; exact ball_expanded_r_range n r h5 hrn

/-- **The worked example.** 14668 words of length 15 have every subsequence of length 12 at
Hamming distance at least three from both alternating patterns of length 12. -/
theorem sub_worked_15_11 : countSub 15 11 = 14668 := by
  rw [sub_count_ball]; exact worked_15_11.2.2

/-! ## 6. Examples (by `decide`) -/

example : runs (alt true 12) = 12 := by decide
example : alt false 12 = [false, true, false, true, false, true, false, true, false, true, false, true] := by decide
example : ham [false, true, false, true, true, true, false, true, false, true, false, true]
    (alt false 12) = 1 := by decide

end QuillSubseq

#print axioms QuillSubseq.runs_alt_word
#print axioms QuillSubseq.alt_of_runs
#print axioms QuillSubseq.runs_iff_alt
#print axioms QuillSubseq.sub_restrict
#print axioms QuillSubseq.sub_extend
#print axioms QuillSubseq.ball_iff_sub
#print axioms QuillSubseq.ball_iff_sub'
#print axioms QuillSubseq.sub_count_ball
#print axioms QuillSubseq.sub_count
#print axioms QuillSubseq.sub_robust_count
#print axioms QuillSubseq.sub_expanded
#print axioms QuillSubseq.sub_expanded_r
#print axioms QuillSubseq.sub_expanded_r_range
#print axioms QuillSubseq.sub_worked_15_11
