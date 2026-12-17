/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
From subsequences to increasing selections of labeled positions.
-/
import QuillSubseq
open PaperII QuillCircle QuillCount QuillUpper QuillLow QuillMid QuillTotal QuillBall
  QuillBallCount QuillSubseq

namespace QuillPositions

/-! ## 1. Selections of positions, and the sign words they read -/

/-- A selection of k positions out of 0, ..., n − 1, written in increasing order. -/
def Selection (n k : Nat) (s : List Nat) : Prop :=
  s.length = k ∧ s.Pairwise (· < ·) ∧ ∀ i ∈ s, i < n

instance (n k : Nat) (s : List Nat) : Decidable (Selection n k s) := by
  unfold Selection; infer_instance

/-- The sign word that the selection s reads off the word z. -/
def read (z : Word) (s : List Nat) : Word := s.map (fun i => z.getD i false)

/-- **The labeled-position criterion.** Every selection of r + 1 of the n positions reads a sign
word at Hamming distance at least three from both alternating patterns of length r + 1. -/
def PosCond (n r : Nat) (z : Word) : Prop :=
  ∀ s : List Nat, Selection n (r + 1) s → ∀ b : Bool, 3 ≤ ham (read z s) (alt b (r + 1))

open Classical in
/-- The number of words z of length n with PosCond n r z. Words are counted, not selections. -/
noncomputable def countPos (n r : Nat) : Nat :=
  ((allWords n).filter (fun z => decide (PosCond n r z))).length

theorem countPos_cnt (n r : Nat) : countPos n r = cnt (PosCond n r) (allWords n) := rfl

theorem read_length (z : Word) (s : List Nat) : (read z s).length = s.length := by
  simp [read]

theorem read_nil (z : Word) : read z [] = [] := rfl

theorem read_cons (z : Word) (i : Nat) (s : List Nat) :
    read z (i :: s) = z.getD i false :: read z s := rfl

/-- Shifting every position by one and putting a letter in front reads the same word. -/
theorem read_shift (a : Bool) (z : Word) : ∀ s : List Nat,
    read (a :: z) (s.map (· + 1)) = read z s
  | [] => rfl
  | i :: s => by
    show (a :: z).getD (i + 1) false :: read (a :: z) (s.map (· + 1)) = z.getD i false :: read z s
    rw [read_shift a z s, List.getD_cons_succ]

/-- Positions all ≥ 1 are the shifts of their predecessors. -/
theorem shift_back : ∀ s : List Nat, (∀ j ∈ s, 0 < j) → (s.map (· - 1)).map (· + 1) = s
  | [], _ => rfl
  | j :: s, h => by
    have hj := h j (List.mem_cons_self)
    have hs := shift_back s (fun k hk => h k (List.mem_cons_of_mem j hk))
    simp only [List.map_cons] at hs ⊢
    rw [hs]
    congr 1
    omega

theorem pairwise_pred (s : List Nat) (hpos : ∀ j ∈ s, 0 < j) (hp : s.Pairwise (· < ·)) :
    (s.map (· - 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact hp.imp_of_mem (fun ha hb hab => by
    have := hpos _ ha
    have := hpos _ hb
    omega)

theorem pairwise_succ (s : List Nat) (hp : s.Pairwise (· < ·)) :
    (s.map (· + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact hp.imp (fun hab => by omega)

/-- **A selection reads a subsequence.** Strictly increasing positions, all inside z, read a
subsequence of z. -/
theorem read_sublist : ∀ (z : Word) (s : List Nat), s.Pairwise (· < ·) →
    (∀ i ∈ s, i < z.length) → (read z s).Sublist z
  | [], [], _, _ => List.Sublist.slnil
  | [], i :: _, _, hb => absurd (hb i (List.mem_cons_self)) (by simp)
  | _ :: _, [], _, _ => List.nil_sublist _
  | a :: z, i :: s, hp, hb => by
    have hpos : ∀ j ∈ s, i < j := (List.pairwise_cons.mp hp).1
    have hps : s.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    cases i with
    | zero =>
      -- the first position is 0: keep a, continue with the others shifted down
      have h0 : ∀ j ∈ s, 0 < j := hpos
      have hrec := read_sublist z (s.map (· - 1)) (pairwise_pred s h0 hps) (by
        intro k hk
        rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
        have h1 := hb j (List.mem_cons_of_mem _ hj)
        have h2 := h0 j hj
        simp only [List.length_cons] at h1
        omega)
      have e : read (a :: z) (0 :: s) = a :: read z (s.map (· - 1)) := by
        rw [read_cons, ← read_shift a z (s.map (· - 1)), shift_back s h0]
        rfl
      rw [e]
      exact List.Sublist.cons₂ a hrec
    | succ i =>
      -- the first position is ≥ 1: drop a, shift every position down
      have h0 : ∀ j ∈ (i + 1) :: s, 0 < j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · have := hpos j hj; omega
      have hrec := read_sublist z (((i + 1) :: s).map (· - 1)) (pairwise_pred _ h0 hp) (by
        intro k hk
        rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
        have h1 := hb j hj
        have h2 := h0 j hj
        simp only [List.length_cons] at h1
        omega)
      have e : read (a :: z) ((i + 1) :: s) = read z (((i + 1) :: s).map (· - 1)) := by
        rw [← read_shift a z, shift_back _ h0]
      rw [e]
      exact List.Sublist.cons a hrec

/-- **Every subsequence is read by a selection.** -/
theorem sel_of_sublist {v z : Word} (h : v.Sublist z) :
    ∃ s : List Nat, s.Pairwise (· < ·) ∧ (∀ i ∈ s, i < z.length) ∧ read z s = v := by
  induction h with
  | slnil => exact ⟨[], List.Pairwise.nil, by simp, rfl⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨s, hp, hb, hr⟩ := ih
    refine ⟨s.map (· + 1), pairwise_succ s hp, ?_, by rw [read_shift, hr]⟩
    intro k hk
    rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
    have := hb j hj
    simp only [List.length_cons]
    omega
  | @cons₂ l₁ l₂ a _ ih =>
    obtain ⟨s, hp, hb, hr⟩ := ih
    refine ⟨0 :: s.map (· + 1), ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, pairwise_succ s hp⟩
      intro k hk
      rcases List.mem_map.mp hk with ⟨j, _, rfl⟩
      omega
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · simp
      · rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
        have := hb j hj
        simp only [List.length_cons]
        omega
    · rw [read_cons, read_shift, hr]
      rfl

/-! ## 2. The equivalence with Lean 12, and the count -/

/-- **Labeled positions and subsequences agree.** For |z| = n, all n and r. -/
theorem pos_iff_sub (n r : Nat) (z : Word) (hz : z.length = n) :
    PosCond n r z ↔ SubCond r z := by
  constructor
  · intro h v hv hl b
    obtain ⟨s, hp, hb, hr⟩ := sel_of_sublist hv
    have hs : s.length = r + 1 := by rw [← read_length z s, hr, hl]
    have := h s ⟨hs, hp, fun i hi => hz ▸ hb i hi⟩ b
    rw [hr] at this
    exact this
  · intro h s ⟨hs, hp, hb⟩ b
    exact h (read z s) (read_sublist z s hp (fun i hi => hz ▸ hb i hi))
      (by rw [read_length, hs]) b

theorem pos_iff_ball (n r : Nat) (z : Word) (hz : z.length = n) :
    PosCond n r z ↔ BallCond n r z :=
  (pos_iff_sub n r z hz).trans (ball_iff_sub n r z hz).symm

/-- **The counts agree**, for all n and r. -/
theorem countPos_sub (n r : Nat) : countPos n r = countSub n r := by
  rw [countPos_cnt, countSub_cnt]
  exact cnt_congr _ _ _ (fun z hz => pos_iff_sub n r z ((mem_allWords n z).mp hz))

theorem countPos_ball (n r : Nat) : countPos n r = countBall n r := by
  rw [countPos_sub, sub_count_ball]

/-- **The count.** For 5 ≤ r < n and t = n + 1 − r. -/
theorem pos_count (n r t : Nat) (h5 : 5 ≤ r) (hrn : r < n) (ht : t = n + 1 - r) :
    countPos n r = 2 * (upperSum n t + lowFormula n t + midFormula n t) := by
  rw [countPos_sub]; exact sub_count n r t h5 hrn ht

theorem pos_robust_count (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countPos n r = countRobust n (n + 1 - r) := by
  rw [countPos_sub]; exact sub_robust_count n r h5 hrn

/-- **Expanded, in t = n + 1 − r.** -/
theorem pos_expanded (n r t : Nat) (h5 : 5 ≤ r) (hrn : r < n) (ht : t = n + 1 - r) :
    countPos n r = 2 * (
      sumBelow (fun i => if i + t + 4 ≤ n then choose (n - 1) i else 0) n
      + (choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1))
      + (choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 1)
          + n * choose (n - (t + 2)) t)) := by
  rw [countPos_sub]; exact sub_expanded n r t h5 hrn ht

/-- **Expanded, in r alone.** -/
theorem pos_expanded_r (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countPos n r = 2 * (
      sumBelow (fun i => if i + 5 ≤ r then choose (n - 1) i else 0) n
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [countPos_sub]; exact sub_expanded_r n r h5 hrn

/-- **Expanded, in r, first sum by its range** i = 0, ..., r − 5. -/
theorem pos_expanded_r_range (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countPos n r = 2 * (
      sumBelow (choose (n - 1)) (r - 4)
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [countPos_sub]; exact sub_expanded_r_range n r h5 hrn

/-- **The worked example.** 14668 words of length 15 pass the test on every one of the
selections of 12 positions out of 15. -/
theorem pos_worked_15_11 : countPos 15 11 = 14668 := by
  rw [countPos_sub]; exact sub_worked_15_11

/-! ## 3. Selections are not sign words -/

/-- All selections of k positions out of n, listed by Pascal's rule: those avoiding position
n − 1, then those using it. -/
def sels : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 => sels n (k + 1) ++ (sels n k).map (· ++ [n])

theorem sel_zero (n : Nat) (s : List Nat) : Selection n 0 s ↔ s = [] := by
  constructor
  · intro ⟨h, _, _⟩; exact List.eq_nil_of_length_eq_zero h
  · rintro rfl; exact ⟨rfl, List.Pairwise.nil, by simp⟩

theorem sel_none (k : Nat) (s : List Nat) : ¬ Selection 0 (k + 1) s := by
  intro ⟨h, _, hb⟩
  cases s with
  | nil => simp at h
  | cons i _ => exact absurd (hb i (List.mem_cons_self)) (by omega)

/-- Pascal's rule for selections: a selection of k + 1 positions out of n + 1 either avoids
position n, or is a selection of k positions out of n followed by n. -/
theorem sel_succ (n k : Nat) (s : List Nat) :
    Selection (n + 1) (k + 1) s ↔
      Selection n (k + 1) s ∨ ∃ t, Selection n k t ∧ s = t ++ [n] := by
  constructor
  · intro ⟨hl, hp, hb⟩
    rcases snoc_cases s with rfl | ⟨L, c, rfl⟩
    · simp at hl
    · have hpL : L.Pairwise (· < ·) := (List.pairwise_append.mp hp).1
      have hlt : ∀ a ∈ L, a < c := fun a ha =>
        (List.pairwise_append.mp hp).2.2 a ha c (List.mem_singleton_self c)
      have hc : c < n + 1 := hb c (by simp)
      have hLl : L.length = k := by simp at hl; omega
      by_cases hcn : c = n
      · subst hcn
        exact Or.inr ⟨L, ⟨hLl, hpL, hlt⟩, rfl⟩
      · refine Or.inl ⟨hl, hp, ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · have := hlt i hi; omega
        · simp at hi; omega
  · rintro (⟨hl, hp, hb⟩ | ⟨t, ⟨hl, hp, hb⟩, rfl⟩)
    · exact ⟨hl, hp, fun i hi => by have := hb i hi; omega⟩
    · refine ⟨by simp [hl], ?_, ?_⟩
      · refine List.pairwise_append.mpr ⟨hp, by simp, ?_⟩
        intro a ha c hc
        simp at hc
        subst hc
        exact hb a ha
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · have := hb i hi; omega
        · simp at hi; omega

/-- **sels lists exactly the selections.** -/
theorem mem_sels : ∀ (n k : Nat) (s : List Nat), s ∈ sels n k ↔ Selection n k s
  | n, 0, s => by
    rw [sel_zero]
    cases n <;> simp [sels]
  | 0, k + 1, s => by
    simp only [sels]
    exact ⟨fun h => by simp at h, fun h => absurd h (sel_none k s)⟩
  | n + 1, k + 1, s => by
    simp only [sels, List.mem_append, List.mem_map]
    rw [sel_succ, mem_sels n (k + 1) s]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, (mem_sels n k t).mp ht, rfl⟩
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, (mem_sels n k t).mpr ht, rfl⟩

/-- **There are choose n k selections.** -/
theorem length_sels : ∀ n k : Nat, (sels n k).length = choose n k
  | n, 0 => by cases n <;> rfl
  | 0, k + 1 => rfl
  | n + 1, k + 1 => by
    simp only [sels, List.length_append, List.length_map, choose]
    rw [length_sels n (k + 1), length_sels n k]
    omega

/-- **Each selection is listed once.** -/
theorem nodup_sels : ∀ n k : Nat, (sels n k).Nodup
  | n, 0 => by cases n <;> simp [sels]
  | 0, k + 1 => by simp [sels]
  | n + 1, k + 1 => by
    simp only [sels]
    refine List.pairwise_append.mpr ⟨nodup_sels n (k + 1), ?_, ?_⟩
    · exact nodup_map_on _ _ (fun x _ y _ h => List.append_cancel_right h) (nodup_sels n k)
    · intro a ha b hb hab
      rcases List.mem_map.mp hb with ⟨t, _, rfl⟩
      have hsel := (mem_sels n (k + 1) a).mp ha
      have := hsel.2.2 n (by rw [hab]; simp)
      omega

/-- PosCond is a finite test: one check per listed selection and sign. -/
theorem pos_iff_sels (n r : Nat) (z : Word) :
    PosCond n r z ↔ ∀ s ∈ sels n (r + 1), ∀ b : Bool, 3 ≤ ham (read z s) (alt b (r + 1)) := by
  constructor
  · intro h s hs b; exact h s ((mem_sels n (r + 1) s).mp hs) b
  · intro h s hs b; exact h s ((mem_sels n (r + 1) s).mpr hs) b

/-- At n = 15, r = 11 each word is tested on 455 selections of 12 positions. -/
theorem sels_15_12 : (sels 15 12).length = 455 := by
  rw [length_sels]; decide

/-- **Selections are not sign words.** Two different selections can read the same sign word. -/
theorem read_not_injective :
    ∃ (z : Word) (s s' : List Nat), Selection 3 2 s ∧ Selection 3 2 s' ∧ s ≠ s' ∧
      read z s = read z s' :=
  ⟨[false, false, false], [0, 1], [0, 2], by decide, by decide, by decide, rfl⟩

/-- The three selections of two positions out of three read the one sign word 00 off 000. -/
example : (sels 3 2).map (read [false, false, false]) =
    [[false, false], [false, false], [false, false]] := by decide

example : sels 3 2 = [[0, 1], [0, 2], [1, 2]] := by decide

/-! ## 4. Consecutive windows are not enough -/

/-- The consecutive positions i, i + 1, ..., i + k − 1. -/
def window (i k : Nat) : List Nat := (List.range k).map (· + i)

/-- The test of PosCond restricted to consecutive windows. -/
def WindowCond (n r : Nat) (z : Word) : Prop :=
  ∀ i, i + (r + 1) ≤ n → ∀ b : Bool, 3 ≤ ham (read z (window i (r + 1))) (alt b (r + 1))

theorem window_sel (n i k : Nat) (h : i + k ≤ n) : Selection n k (window i k) := by
  refine ⟨by simp [window], ?_, ?_⟩
  · unfold window
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := k)).imp (fun hab => by omega)
  · intro j hj
    simp only [window, List.mem_map, List.mem_range] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    omega

theorem window_succ (i k : Nat) : window (i + 1) k = (window i k).map (· + 1) := by
  simp only [window, List.map_map]
  congr 1

theorem read_range : ∀ (z : Word) (k : Nat), k ≤ z.length → read z (List.range k) = z.take k
  | _, 0, _ => rfl
  | [], _ + 1, h => by simp at h
  | a :: z, k + 1, h => by
    rw [List.range_succ_eq_map, read_cons]
    have e : List.map Nat.succ (List.range k) = (List.range k).map (· + 1) := rfl
    rw [e, read_shift, read_range z k (by simp at h; omega)]
    rfl

/-- **A window reads a block of consecutive letters**: window i k reads (z.drop i).take k. -/
theorem window_read : ∀ (z : Word) (i k : Nat), i + k ≤ z.length →
    read z (window i k) = (z.drop i).take k
  | z, 0, k, h => by
    have e : window 0 k = List.range k := by simp [window]
    rw [e, read_range z k (by omega)]
    rfl
  | [], _ + 1, _, h => by simp at h
  | a :: z, i + 1, k, h => by
    rw [window_succ, read_shift, window_read z i k (by simp at h; omega)]
    rfl

/-- **Windows only lose information.** -/
theorem pos_window (n r : Nat) (z : Word) (h : PosCond n r z) : WindowCond n r z :=
  fun i hi b => h _ (window_sel n i (r + 1) hi) b

/-- Astra's centre word 000000010010101. -/
def centre : Word :=
  [false, false, false, false, false, false, false, true, false, false, true, false, true, false,
    true]

/-- The selection that catches it: positions 1..5, 8, 9, 11..15 counted from 1
(positions 6, 7 and 10 omitted). -/
def catcher : List Nat := [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14]

/-- **The converse fails.** All four consecutive windows of length 12 of the centre are at
distance ≥ 3 from both patterns, but the selection `catcher` reads 000001010101, at distance 2
from 010101010101. -/
theorem window_counterexample : WindowCond 15 11 centre ∧ ¬ PosCond 15 11 centre := by
  constructor
  · intro i hi b
    have key : ∀ j, j < 4 → ∀ b : Bool, 3 ≤ ham (read centre (window j 12)) (alt b 12) := by
      decide
    exact key i (by omega) b
  · intro h
    have hc := h catcher (by decide) false
    revert hc
    decide

example : read centre catcher =
    [false, false, false, false, false, true, false, true, false, true, false, true] := by decide
example : ham (read centre catcher) (alt false 12) = 2 := by decide
example : (List.range 4).map (fun j => (ham (read centre (window j 12)) (alt false 12),
    ham (read centre (window j 12)) (alt true 12))) = [(6, 6), (5, 7), (7, 5), (4, 8)] := by
  decide

end QuillPositions

#print axioms QuillPositions.read_sublist
#print axioms QuillPositions.sel_of_sublist
#print axioms QuillPositions.pos_iff_sub
#print axioms QuillPositions.pos_iff_ball
#print axioms QuillPositions.countPos_sub
#print axioms QuillPositions.countPos_ball
#print axioms QuillPositions.pos_count
#print axioms QuillPositions.pos_robust_count
#print axioms QuillPositions.pos_expanded
#print axioms QuillPositions.pos_expanded_r
#print axioms QuillPositions.pos_expanded_r_range
#print axioms QuillPositions.pos_worked_15_11
#print axioms QuillPositions.mem_sels
#print axioms QuillPositions.length_sels
#print axioms QuillPositions.nodup_sels
#print axioms QuillPositions.pos_iff_sels
#print axioms QuillPositions.sels_15_12
#print axioms QuillPositions.read_not_injective
#print axioms QuillPositions.window_sel
#print axioms QuillPositions.window_read
#print axioms QuillPositions.pos_window
#print axioms QuillPositions.window_counterexample
