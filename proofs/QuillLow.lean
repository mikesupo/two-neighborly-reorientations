/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
The lower branch with exactly t marks.
-/
import QuillUpper
open PaperII QuillCircle QuillGaps QuillMarks QuillCount QuillUpper

namespace QuillLow

/-! ## 1. Close read on the line -/

/-- Two marks one or two steps apart inside the list. -/
def Near (L : List Bool) : Prop :=
  ∃ A B : List Bool, L = A ++ true :: true :: B ∨ L = A ++ true :: false :: true :: B

/-- Two marks one or two steps apart across the end of the list. -/
def Wrap (L : List Bool) : Prop :=
  (∃ A, L = true :: (A ++ [true])) ∨ (∃ A, L = true :: (A ++ [true, false])) ∨
    (∃ A, L = false :: true :: (A ++ [true]))

theorem close_iff (L : List Bool) : Close L ↔ Near L ∨ Wrap L := by
  constructor
  · rintro ⟨M, ⟨U, V, hL, hM⟩, hp⟩
    subst hL; subst hM
    rcases V with _ | ⟨x, _ | ⟨y, _ | ⟨z, V⟩⟩⟩
    · rcases hp with ⟨R, h⟩ | ⟨R, h⟩
      · exact Or.inl ⟨[], R, Or.inl (by simpa using h)⟩
      · exact Or.inl ⟨[], R, Or.inr (by simpa using h)⟩
    · rcases hp with ⟨R, h⟩ | ⟨R, h⟩
      · simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨R, by simp⟩)
      · simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inr (Or.inr ⟨R, by simp⟩))
    · rcases hp with ⟨R, h⟩ | ⟨R, h⟩
      · simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inl ⟨U, [], Or.inl rfl⟩
      · simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨R, by simp⟩))
    · rcases hp with ⟨R, h⟩ | ⟨R, h⟩
      · simp at h
        obtain ⟨rfl, rfl, _⟩ := h
        exact Or.inl ⟨U, z :: V, Or.inl rfl⟩
      · simp at h
        obtain ⟨rfl, rfl, rfl, _⟩ := h
        exact Or.inl ⟨U, V, Or.inr rfl⟩
  · rintro (⟨A, B, h | h⟩ | ⟨A, h⟩ | ⟨A, h⟩ | ⟨A, h⟩)
    · exact ⟨_, ⟨A, _, h, rfl⟩, Or.inl ⟨B ++ A, by simp⟩⟩
    · exact ⟨_, ⟨A, _, h, rfl⟩, Or.inr ⟨B ++ A, by simp⟩⟩
    · exact ⟨_, ⟨true :: A, [true], by rw [h]; simp, rfl⟩, Or.inl ⟨A, rfl⟩⟩
    · exact ⟨_, ⟨true :: A, [true, false], by rw [h]; simp, rfl⟩, Or.inr ⟨A, rfl⟩⟩
    · exact ⟨_, ⟨false :: true :: A, [true], by rw [h]; simp, rfl⟩, Or.inr ⟨A, rfl⟩⟩

theorem near_cons (a : Bool) (v : List Bool) :
    Near (a :: v) ↔
      (a = true ∧ ((∃ B, v = true :: B) ∨ (∃ B, v = false :: true :: B))) ∨ Near v := by
  constructor
  · rintro ⟨A, B, h | h⟩
    · cases A with
      | nil => simp at h; exact Or.inl ⟨h.1, Or.inl ⟨B, h.2⟩⟩
      | cons c A => simp at h; exact Or.inr ⟨A, B, Or.inl h.2⟩
    · cases A with
      | nil => simp at h; exact Or.inl ⟨h.1, Or.inr ⟨B, h.2⟩⟩
      | cons c A => simp at h; exact Or.inr ⟨A, B, Or.inr h.2⟩
  · rintro (⟨rfl, ⟨B, rfl⟩ | ⟨B, rfl⟩⟩ | ⟨A, B, h | h⟩)
    · exact ⟨[], B, Or.inl rfl⟩
    · exact ⟨[], B, Or.inr rfl⟩
    · exact ⟨a :: A, B, Or.inl (by rw [h]; rfl)⟩
    · exact ⟨a :: A, B, Or.inr (by rw [h]; rfl)⟩

theorem near_nil : ¬ Near [] := by
  rintro ⟨A, B, h | h⟩ <;> cases A <;> simp at h

theorem near_false (v : List Bool) : Near (false :: v) ↔ Near v := by
  rw [near_cons]; simp

/-! ## 2. Reading left to right -/

/-- `Ok s v`: v can follow a mark that still owes `s` unmarked entries. -/
def Ok : Nat → List Bool → Prop
  | _, [] => True
  | s, false :: v => Ok (s - 1) v
  | 0, true :: v => Ok 2 v
  | _ + 1, true :: _ => False

theorem ok_nil (s : Nat) : Ok s [] = True := by cases s <;> rfl
theorem ok_false (s : Nat) (v : List Bool) : Ok s (false :: v) = Ok (s - 1) v := by cases s <;> rfl
theorem ok_true_zero (v : List Bool) : Ok 0 (true :: v) = Ok 2 v := rfl
theorem ok_true_succ (s : Nat) (v : List Bool) : Ok (s + 1) (true :: v) = False := rfl

theorem ok_near : ∀ v : List Bool,
    (Ok 0 v ↔ ¬ Near v) ∧ (Ok 1 v ↔ ¬ Near (true :: false :: v)) ∧ (Ok 2 v ↔ ¬ Near (true :: v))
  | [] => by
    refine ⟨?_, ?_, ?_⟩
    · rw [ok_nil]; simp [near_nil]
    · rw [ok_nil]; simp [near_cons, near_nil]
    · rw [ok_nil]; simp [near_cons, near_nil]
  | false :: w => by
    have ih := ok_near w
    refine ⟨?_, ?_, ?_⟩
    · rw [ok_false, near_false]; exact ih.1
    · rw [ok_false, near_cons, near_false, near_false]; simp; exact ih.1
    · rw [ok_false]; exact ih.2.1
  | true :: w => by
    have ih := ok_near w
    refine ⟨?_, ?_, ?_⟩
    · rw [ok_true_zero]; exact ih.2.2
    · rw [ok_true_succ]; simp; exact ⟨[], w, Or.inr rfl⟩
    · rw [ok_true_succ]; simp; exact ⟨[], w, Or.inl rfl⟩

/-- Appending an unmarked entry changes nothing. -/
theorem ok_snoc : ∀ (u : List Bool) (s : Nat), Ok s (u ++ [false]) ↔ Ok s u
  | [], s => by rw [List.nil_append, ok_false, ok_nil, ok_nil]
  | false :: u, s => by rw [List.cons_append, ok_false, ok_false]; exact ok_snoc u (s - 1)
  | true :: u, 0 => by rw [List.cons_append, ok_true_zero, ok_true_zero]; exact ok_snoc u 2
  | true :: u, s + 1 => by rw [List.cons_append, ok_true_succ, ok_true_succ]

/-! ## 3. Binomial facts for `QuillUpper.choose` -/

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (a k : Nat) : choose (a + 1) (k + 1) = choose a k + choose a (k + 1) := rfl

theorem choose_lt : ∀ (a k : Nat), a < k → choose a k = 0
  | 0, k + 1, _ => rfl
  | a + 1, k + 1, h => by
    rw [choose_succ_succ, choose_lt a k (by omega), choose_lt a (k + 1) (by omega)]

theorem choose_self : ∀ a : Nat, choose a a = 1
  | 0 => rfl
  | a + 1 => by rw [choose_succ_succ, choose_self a, choose_lt a (a + 1) (by omega)]

/-! ## 4. The line count -/

/-- Lists of length m with k marks that `Ok s` accepts. -/
noncomputable def okCount (m k s : Nat) : Nat := cnt (fun v => Ok s v ∧ chosen v = k) (allWords m)

theorem okCount_eq : ∀ (m k s : Nat), okCount m k s = choose (m + 2 - 2 * k - s) k
  | 0, k, s => by
    unfold okCount
    show cnt _ [[]] = _
    rw [cnt_cons, cnt_nil]
    cases k with
    | zero =>
      rw [ind_of ⟨by rw [ok_nil]; trivial, rfl⟩, choose_zero]
    | succ j =>
      rw [ind_of_not (by rintro ⟨_, h⟩; simp [chosen] at h),
        show 0 + 2 - 2 * (j + 1) - s = 0 by omega]
      rfl
  | m + 1, k, s => by
    unfold okCount
    rw [cnt_succ]
    rw [cnt_congr (fun v => Ok s (false :: v) ∧ chosen (false :: v) = k)
      (fun v => Ok (s - 1) v ∧ chosen v = k) _ (fun v _ => by dsimp only; rw [ok_false, chosen_false])]
    cases s with
    | succ s =>
      rw [cnt_congr (fun v => Ok (s + 1) (true :: v) ∧ chosen (true :: v) = k) (fun _ => False) _
        (fun v _ => by dsimp only; rw [ok_true_succ]; simp), cnt_false]
      have e := okCount_eq m k s
      unfold okCount at e
      rw [show s + 1 - 1 = s by omega, e, Nat.add_zero,
        show m + 1 + 2 - 2 * k - (s + 1) = m + 2 - 2 * k - s by omega]
    | zero =>
      have e0 := okCount_eq m k 0
      unfold okCount at e0
      rw [show (0 : Nat) - 1 = 0 by omega, e0]
      cases k with
      | zero =>
        rw [cnt_congr (fun v => Ok 0 (true :: v) ∧ chosen (true :: v) = 0) (fun _ => False) _
          (fun v _ => by dsimp only; rw [chosen_true]; simp), cnt_false, choose_zero, choose_zero]
      | succ j =>
        rw [cnt_congr (fun v => Ok 0 (true :: v) ∧ chosen (true :: v) = j + 1)
          (fun v => Ok 2 v ∧ chosen v = j) _
          (fun v _ => by dsimp only; rw [ok_true_zero, chosen_true]; constructor <;> intro h <;>
            exact ⟨h.1, by omega⟩)]
        have e2 := okCount_eq m j 2
        unfold okCount at e2
        rw [e2]
        by_cases h : 2 * j ≤ m
        · rw [show m + 2 - 2 * (j + 1) - 0 = m - 2 * j by omega,
            show m + 2 - 2 * j - 2 = m - 2 * j by omega,
            show m + 1 + 2 - 2 * (j + 1) - 0 = (m - 2 * j) + 1 by omega, choose_succ_succ]
          omega
        · rw [show m + 2 - 2 * (j + 1) - 0 = 0 by omega, show m + 2 - 2 * j - 2 = 0 by omega,
            show m + 1 + 2 - 2 * (j + 1) - 0 = 0 by omega,
            choose_lt 0 j (by omega), choose_zero_succ]

/-! ## 5. Splitting a list at its end -/

theorem cnt_snoc : ∀ (m : Nat) (P : List Bool → Prop),
    cnt P (allWords (m + 1)) =
      cnt (fun v => P (v ++ [false])) (allWords m) + cnt (fun v => P (v ++ [true])) (allWords m)
  | 0, P => by
    rw [cnt_succ]
    show cnt _ [[]] + cnt _ [[]] = cnt _ [[]] + cnt _ [[]]
    simp only [cnt_cons, cnt_nil, List.nil_append]
  | m + 1, P => by
    rw [cnt_succ P (m + 1), cnt_snoc m (fun v => P (false :: v)),
      cnt_snoc m (fun v => P (true :: v)), cnt_succ (fun v => P (v ++ [false])) m,
      cnt_succ (fun v => P (v ++ [true])) m]
    simp only [List.cons_append]
    omega

/-! ## 6. The circle count -/

theorem low_iff (t : Nat) (G : List Bool) : Low t G ↔ chosen G = t ∧ ¬ Near G ∧ ¬ Wrap G := by
  unfold Low
  rw [close_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h.elim h2 h3⟩

theorem rev_ne {u A : List Bool} {a b : Bool} (hab : a ≠ b) (h : u ++ [a] = A ++ [b]) : False := by
  have h' := congrArg List.reverse h
  simp at h'
  exact hab h'.1

theorem wrap_ff (v : List Bool) : ¬ Wrap (false :: false :: v) := by
  rintro (⟨A, h⟩ | ⟨A, h⟩ | ⟨A, h⟩) <;> simp at h

theorem wrap_ftf (u : List Bool) : ¬ Wrap (false :: true :: (u ++ [false])) := by
  rintro (⟨A, h⟩ | ⟨A, h⟩ | ⟨A, h⟩)
  · simp at h
  · simp at h
  · simp at h; exact rev_ne (a := false) (b := true) (by decide) h

theorem wrap_tff (u : List Bool) : ¬ Wrap (true :: ((u ++ [false]) ++ [false])) := by
  rintro (⟨A, h⟩ | ⟨A, h⟩ | ⟨A, h⟩)
  · simp at h
    exact rev_ne (u := u ++ [false]) (a := false) (b := true) (by decide) (by simpa using h)
  · simp at h
    have h' := congrArg List.reverse h
    simp at h'
  · simp at h

theorem near_ff (v : List Bool) : ¬ Near (false :: false :: v) ↔ Ok 0 v := by
  rw [near_false, near_false]; exact (ok_near v).1.symm

theorem near_ftf (u : List Bool) : ¬ Near (false :: true :: (u ++ [false])) ↔ Ok 2 u := by
  rw [near_false, ← (ok_near _).2.2, ok_snoc]

theorem near_tff (u : List Bool) : ¬ Near (true :: ((u ++ [false]) ++ [false])) ↔ Ok 2 u := by
  rw [← (ok_near _).2.2, ok_snoc, ok_snoc]

theorem chosen_snoc_false (u : List Bool) : chosen (u ++ [false]) = chosen u := by
  rw [chosen_append]; simp [chosen]

theorem chosen_snoc_true (u : List Bool) : chosen (u ++ [true]) = chosen u + 1 := by
  rw [chosen_append]; simp [chosen]

/-- Lists starting false, false. -/
theorem part_ff (m t : Nat) :
    cnt (fun v => Low t (false :: false :: v)) (allWords m) = okCount m t 0 := by
  unfold okCount
  apply cnt_congr
  intro v _
  dsimp only
  rw [low_iff, chosen_false, chosen_false, near_ff]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, wrap_ff v⟩

/-- Lists starting false, true: they end false, and the middle is read by `Ok 2`. -/
theorem part_ft (m t : Nat) (ht : 1 ≤ t) :
    cnt (fun v => Low t (false :: true :: v)) (allWords (m + 1)) = okCount m (t - 1) 2 := by
  rw [cnt_snoc]
  rw [cnt_congr (fun v => Low t (false :: true :: (v ++ [true]))) (fun _ => False) _
    (fun u _ => by
      dsimp only
      rw [low_iff]
      exact ⟨fun h => h.2.2 (Or.inr (Or.inr ⟨u, rfl⟩)), False.elim⟩), cnt_false]
  unfold okCount
  rw [Nat.add_zero]
  apply cnt_congr
  intro u _
  dsimp only
  rw [low_iff, chosen_false, chosen_true, chosen_snoc_false, near_ftf]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, wrap_ftf u⟩

/-- Lists starting true: they end false, false, and the middle is read by `Ok 2`. -/
theorem part_t (m t : Nat) (ht : 1 ≤ t) :
    cnt (fun v => Low t (true :: v)) (allWords (m + 2)) = okCount m (t - 1) 2 := by
  rw [cnt_snoc (m + 1)]
  rw [cnt_congr (fun v => Low t (true :: (v ++ [true]))) (fun _ => False) _
    (fun v _ => by
      dsimp only
      rw [low_iff]
      exact ⟨fun h => h.2.2 (Or.inl ⟨v, rfl⟩), False.elim⟩), cnt_false, Nat.add_zero]
  rw [cnt_snoc m]
  rw [cnt_congr (fun v => Low t (true :: ((v ++ [true]) ++ [false]))) (fun _ => False) _
    (fun v _ => by
      dsimp only
      rw [low_iff]
      exact ⟨fun h => h.2.2 (Or.inr (Or.inl ⟨v, by simp⟩)), False.elim⟩), cnt_false, Nat.add_zero]
  unfold okCount
  apply cnt_congr
  intro u _
  dsimp only
  rw [low_iff, chosen_true, chosen_snoc_false, chosen_snoc_false, near_tff]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, wrap_tff u⟩

/-- The three parts, for lengths at least 3. -/
theorem low_three (m t : Nat) (ht : 1 ≤ t) :
    countLow (m + 3) t = okCount (m + 1) t 0 + 2 * okCount m (t - 1) 2 := by
  unfold countLow
  rw [cnt_succ (Low t) (m + 2), cnt_succ (fun v => Low t (false :: v)) (m + 1), part_ff,
    part_ft m t ht, part_t m t ht]
  omega

/-- No Low list has length 1 or 2 once t ≥ 2. -/
theorem low_short (t : Nat) (ht : 2 ≤ t) (G : List Bool) (hG : G.length ≤ 2) : ¬ Low t G := by
  rw [low_iff]
  rintro ⟨h1, h2, _⟩
  match G, hG with
  | [], _ => simp [chosen] at h1; omega
  | [a], _ => cases a <;> simp [chosen] at h1 <;> omega
  | [a, b], _ =>
    cases a <;> cases b <;> simp [chosen] at h1 <;> try omega
    exact h2 ⟨[], [], Or.inl rfl⟩

theorem low_small (n t : Nat) (ht : 2 ≤ t) (hn : n ≤ 2) : countLow n t = 0 := by
  unfold countLow
  rw [cnt_congr (Low t) (fun _ => False) _
    (fun G hG => ⟨fun h => low_short t ht G (by rw [len_of_mem hG]; exact hn) h, False.elim⟩)]
  exact cnt_false _

/-- **The Low branch.** For n ≥ 1 and t ≥ 2, the number of labelled gap lists of length n with
exactly t marks, no two of them one or two steps apart round the circle, is
C(n − 2t, t) + 2 C(n − 2t − 1, t − 1), with `QuillUpper.choose` and truncated subtraction. -/
theorem low_count (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countLow n t = choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1) := by
  by_cases h : n ≤ 2
  · rw [low_small n t ht h, show n - 2 * t = 0 by omega, show 0 - 1 = 0 from rfl,
      choose_lt 0 t (by omega), choose_lt 0 (t - 1) (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [low_three m t (by omega), okCount_eq, okCount_eq]
    rw [show m + 1 + 2 - 2 * t - 0 = m + 3 - 2 * t by omega,
      show m + 2 - 2 * (t - 1) - 2 = m + 3 - 2 * t - 1 by omega]

/-- The right-hand side, as a computable function, for the examples. -/
def lowFormula (n t : Nat) : Nat := choose (n - 2 * t) t + 2 * choose (n - 2 * t - 1) (t - 1)

/-- **Empty range.** For t ≥ 2 and n < 3t (n = 0 included) there is no Low list, and the
formula is 0 as well. -/
theorem low_empty (n t : Nat) (ht : 2 ≤ t) (h : n < 3 * t) : countLow n t = 0 ∧ lowFormula n t = 0 := by
  have hf : lowFormula n t = 0 := by
    unfold lowFormula
    rw [choose_lt (n - 2 * t) t (by omega), choose_lt (n - 2 * t - 1) (t - 1) (by omega)]
  refine ⟨?_, hf⟩
  cases n with
  | zero => exact low_small 0 t ht (by omega)
  | succ k => rw [low_count (k + 1) t (by omega) ht]; exact hf

/-- **First nonempty case.** For t ≥ 2 and n = 3t there are exactly 3 Low lists: the pattern
true, false, false repeated t times, and its two other rotations. The formula gives 1 + 2 · 1. -/
theorem low_first (t : Nat) (ht : 2 ≤ t) :
    countLow (3 * t) t = 3 ∧ choose (3 * t - 2 * t) t = 1 ∧ choose (3 * t - 2 * t - 1) (t - 1) = 1 := by
  have h1 : choose (3 * t - 2 * t) t = 1 := by rw [show 3 * t - 2 * t = t by omega, choose_self]
  have h2 : choose (3 * t - 2 * t - 1) (t - 1) = 1 := by
    rw [show 3 * t - 2 * t - 1 = t - 1 by omega, choose_self]
  refine ⟨?_, h1, h2⟩
  rw [low_count (3 * t) t (by omega) ht, h1, h2]

/-! ## 7. Examples (by `decide`) -/

example : lowFormula 8 2 = 12 := by decide
example : lowFormula 10 2 = 25 := by decide
example : lowFormula 10 3 = 10 := by decide
example : lowFormula 12 4 = 3 := by decide
example : lowFormula 15 5 = 3 := by decide
example : lowFormula 14 3 = 98 := by decide
example : lowFormula 11 4 = 0 := by decide
example : okCount 0 0 0 = 1 := by rw [okCount_eq]; rfl

end QuillLow

#print axioms QuillLow.close_iff
#print axioms QuillLow.near_cons
#print axioms QuillLow.ok_near
#print axioms QuillLow.ok_snoc
#print axioms QuillLow.choose_lt
#print axioms QuillLow.choose_self
#print axioms QuillLow.okCount_eq
#print axioms QuillLow.cnt_snoc
#print axioms QuillLow.part_ff
#print axioms QuillLow.part_ft
#print axioms QuillLow.part_t
#print axioms QuillLow.low_three
#print axioms QuillLow.low_short
#print axioms QuillLow.low_small
#print axioms QuillLow.low_count
#print axioms QuillLow.low_empty
#print axioms QuillLow.low_first
