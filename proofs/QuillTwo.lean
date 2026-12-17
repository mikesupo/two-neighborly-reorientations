/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
The three cases for robustness against two deletions.
-/
import QuillCost
open PaperII QuillCircle QuillCost

namespace QuillTwo

/-! ## 1. Every stretch holds at least one sign -/

theorem arcs_pos (w : Word) (t : Nat) : ∀ x ∈ arcs t (rle w), 0 < x := by
  cases w with
  | nil => intro x hx; simp [arcs, rle, pooled] at hx
  | cons a w =>
    obtain ⟨_, hx, _⟩ := rle_spec a w
    unfold arcs
    split
    · exact hx
    · intro x hm
      cases e : rle (a :: w) with
      | nil => rw [e] at hm; simp [pooled] at hm
      | cons y ys =>
        rw [e] at hm hx
        have hy : 0 < y := hx y (by simp)
        simp only [pooled] at hm
        split at hm
        · simp at hm
        · rcases List.mem_cons.mp hm with h | h
          · omega
          · exact hx x (List.mem_cons_of_mem y (List.dropLast_subset ys h))

/-! ## 2. Facts about masks -/

theorem flagged_ge_chosen : ∀ (xs : List Nat) (A : List Bool), (∀ x ∈ xs, 0 < x) →
    xs.length = A.length → chosen A ≤ flagged xs A
  | [], [], _, _ => Nat.le_refl _
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, a :: A, hp, hl => by
    have ih := flagged_ge_chosen xs A (fun y hy => hp y (List.mem_cons_of_mem x hy)) (by simpa using hl)
    have hx := hp x (by simp)
    cases a <;> simp [chosen, flagged] <;> omega

theorem flagged_append : ∀ (L : List Nat) (A : List Bool) (M : List Nat) (B : List Bool),
    L.length = A.length → flagged (L ++ M) (A ++ B) = flagged L A + flagged M B
  | [], [], _, _, _ => by simp [flagged]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: L, a :: A, M, B, h => by
    have ih := flagged_append L A M B (by simpa using h)
    simp only [List.cons_append, flagged, ih]
    omega

/-- The first selected entry of a mask that selects something. -/
theorem first_true : ∀ A : List Bool, 0 < chosen A →
    ∃ (n : Nat) (B : List Bool), A = List.replicate n false ++ true :: B ∧ chosen B + 1 = chosen A
  | [], h => by simp [chosen] at h
  | true :: A, _ => ⟨0, A, rfl, by simp [chosen]; omega⟩
  | false :: A, h => by
    obtain ⟨n, B, e, c⟩ := first_true A (by simpa [chosen] using h)
    exact ⟨n + 1, B, by rw [e]; rfl, by simp [chosen]; omega⟩

theorem none_of_zero : ∀ A : List Bool, chosen A = 0 → A = List.replicate A.length false
  | [], _ => rfl
  | true :: A, h => by simp [chosen] at h
  | false :: A, h => by
    have := none_of_zero A (by simpa [chosen] using h)
    simp only [List.length_cons, List.replicate_succ]
    rw [← this]

/-- Split a list of stretches where a mask has its first selected entry. -/
theorem split_at : ∀ (n : Nat) (B : List Bool) (xs : List Nat), xs.length = n + 1 + B.length →
    ∃ (L : List Nat) (x : Nat) (R : List Nat), xs = L ++ x :: R ∧ L.length = n ∧ R.length = B.length
  | _, _, [], h => by simp at h; omega
  | 0, B, x :: R, h => ⟨[], x, R, rfl, rfl, by simp at h; omega⟩
  | n + 1, B, y :: xs, h => by
    obtain ⟨L, x, R, e, hL, hR⟩ := split_at n B xs (by simp at h; omega)
    exact ⟨y :: L, x, R, by rw [e]; rfl, by simp [hL], hR⟩

theorem flagged_first (L : List Nat) (x : Nat) (R : List Nat) (B : List Bool) :
    flagged (L ++ x :: R) (List.replicate L.length false ++ true :: B) = x + flagged R B := by
  rw [flagged_append L _ _ _ (by simp), flagged_none]
  simp [flagged]

/-! ## 3. Spacing on the circle for masks of one or two selections -/

theorem spaced_pre : ∀ (a : Nat) (C : List Bool), Spaced true C →
    Spaced false (List.replicate a false ++ true :: C)
  | 0, _, h => ⟨fun e => absurd e (by decide), h⟩
  | a + 1, C, h => ⟨fun _ => rfl, spaced_pre a C h⟩

theorem spaced_gap (b : Nat) (C : List Bool) (h : Spaced true C) :
    Spaced true (List.replicate (b + 1) false ++ true :: C) :=
  ⟨fun _ => rfl, spaced_pre b C h⟩

theorem not_spaced_double : ∀ (n : Nat) (p : Bool) (C : List Bool),
    ¬ Spaced p (List.replicate n false ++ true :: true :: C)
  | 0, _, _, h => absurd (h.2.1 rfl) (by decide)
  | n + 1, _, C, h => not_spaced_double n false C h.2

theorem lastD_append : ∀ (X Y : List Bool) (d : Bool),
    (X ++ Y).getLastD d = Y.getLastD (X.getLastD d)
  | [], _, _ => rfl
  | x :: X, Y, d => by
    rw [List.cons_append, List.getLastD_cons, List.getLastD_cons, lastD_append X Y x]

theorem lastD_rep : ∀ (c : Nat) (d : Bool), (List.replicate (c + 1) false).getLastD d = false
  | 0, _ => rfl
  | c + 1, d => by rw [List.replicate_succ, List.getLastD_cons, lastD_rep c false]

theorem lastD_true (X : List Bool) (d : Bool) : (X ++ [true]).getLastD d = true := by
  rw [lastD_append]; rfl

theorem headD_rep (a : Nat) (Y : List Bool) : (List.replicate (a + 1) false ++ Y).headD false = false := by
  rfl

/-- One selection, with something unselected on the circle: an admissible mask for j = 1. -/
theorem ring_one (a c : Nat) (h : 1 ≤ a + c) :
    Ring (List.replicate a false ++ true :: List.replicate c false) := by
  refine ⟨spaced_pre a _ (spaced_none true c), ?_⟩
  cases a with
  | succ a => rw [headD_rep]; rfl
  | zero =>
    cases c with
    | zero => omega
    | succ c =>
      have : (List.replicate 0 false ++ true :: List.replicate (c + 1) false).getLastD false = false := by
        rw [lastD_append, List.getLastD_cons, lastD_rep]
      rw [this]; cases (List.replicate 0 false ++ true :: List.replicate (c + 1) false).headD false <;> rfl

/-- Two selections, not side by side and not both at the ends: an admissible mask for j = 2. -/
theorem ring_two (a b c : Nat) (h : 1 ≤ a + c) :
    Ring (List.replicate a false ++ true :: (List.replicate (b + 1) false ++ true :: List.replicate c false)) := by
  refine ⟨spaced_pre a _ (spaced_gap b _ (spaced_none true c)), ?_⟩
  cases a with
  | succ a => rw [headD_rep]; rfl
  | zero =>
    cases c with
    | zero => omega
    | succ c =>
      have : (List.replicate 0 false ++ true :: (List.replicate (b + 1) false ++ true ::
          List.replicate (c + 1) false)).getLastD false = false := by
        rw [lastD_append, List.getLastD_cons, lastD_append, List.getLastD_cons, lastD_rep]
      rw [this]; cases (List.replicate 0 false ++ true :: (List.replicate (b + 1) false ++ true ::
          List.replicate (c + 1) false)).headD false <;> rfl

/-! ## 4. The exact minimum as a test -/

/-- Twins: two stretches of exactly one sign, not neighbours along the line (`M` nonempty) and not
neighbours across the closing point (`L` or `R` nonempty). -/
def Twins (xs : List Nat) : Prop :=
  ∃ L M R : List Nat, xs = L ++ 1 :: (M ++ 1 :: R) ∧ M ≠ [] ∧ (L ≠ [] ∨ R ≠ [])

/-- **From Lean 01.** Above the threshold, the cost is at most `q` exactly when some admissible mask
flags at most `q` signs. -/
theorem cost_le_iff (w : Word) (t q : Nat) (ht : 2 ≤ t) (hp : t ≤ (arcs t (rle w)).length) :
    cost t w ≤ q ↔
      ∃ A : List Bool, Admissible (arcs t (rle w)).length (1 + ((arcs t (rle w)).length - t) / 2) A ∧
        flagged (arcs t (rle w)) A ≤ q := by
  constructor
  · intro h
    obtain ⟨A, hA, hf⟩ := cost_attained w t ht hp
    exact ⟨A, hA, by omega⟩
  · rintro ⟨A, hA, hf⟩
    exact Nat.le_trans (cost_optimal w t ht hp A hA) hf

/-- The radius-two test is the exact minimum compared with 2. -/
theorem robust_two (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : t ≤ (arcs t (rle w)).length) :
    Robust w t 2 ↔
      ¬ ∃ A : List Bool, Admissible (arcs t (rle w)).length (1 + ((arcs t (rle w)).length - t) / 2) A ∧
        flagged (arcs t (rle w)) A ≤ 2 := by
  rw [robust_iff_lt w t 2 (by omega), ← cost_le_iff w t 2 ht hp]
  omega

/-! ## 5. The four classes -/

/-- **Fewer stretches than the target.** The test fails, at budget 2 as at every budget. -/
theorem two_below (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : (arcs t (rle w)).length < t) :
    ¬ Robust w t 2 := by
  rw [robust_iff_lt w t 2 (by omega), cost_below w t ht hp]
  omega

/-- **At least four more stretches than the target.** The test passes: three stretches would have
to go, and each holds at least one sign. -/
theorem two_wide (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : t + 4 ≤ (arcs t (rle w)).length) :
    Robust w t 2 := by
  rw [robust_two w t ht (by omega)]
  rintro ⟨A, ⟨hl, _, hc⟩, hf⟩
  have := flagged_ge_chosen _ A (arcs_pos w t) hl.symm
  omega

/-- **As many stretches as the target.** The test passes exactly when every stretch holds at
least three signs. -/
theorem two_equal (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : (arcs t (rle w)).length = t) :
    Robust w t 2 ↔ ∀ x ∈ arcs t (rle w), 3 ≤ x := by
  rw [robust_two w t ht (by omega)]
  have hj : 1 + ((arcs t (rle w)).length - t) / 2 = 1 := by rw [hp]; simp
  rw [hj]
  constructor
  · intro h x hx
    apply Nat.le_of_not_lt
    intro hlt
    apply h
    obtain ⟨L, R, e⟩ := List.append_of_mem hx
    have hlen : L.length + R.length + 1 = t := by rw [← hp, e]; simp; omega
    refine ⟨List.replicate L.length false ++ true :: List.replicate R.length false,
      ⟨by rw [e]; simp, ring_one _ _ (by omega), ?_⟩, ?_⟩
    · rw [chosen_append, chosen_none]; simp [chosen, chosen_none]
    · rw [e, flagged_first, flagged_none]; omega
  · rintro h ⟨A, ⟨hl, _, hc⟩, hf⟩
    obtain ⟨n, B, eA, cB⟩ := first_true A (by omega)
    have hB := none_of_zero B (by omega)
    obtain ⟨L, x, R, e, hL, hR⟩ := split_at n B (arcs t (rle w)) (by rw [← hl, eA]; simp; omega)
    rw [e, eA, ← hL, flagged_first, hB, ← hR, flagged_none] at hf
    have := h x (by rw [e]; simp)
    omega

/-- **Two more stretches than the target.** The test passes exactly when there are no twins. -/
theorem two_plus (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : (arcs t (rle w)).length = t + 2) :
    Robust w t 2 ↔ ¬ Twins (arcs t (rle w)) := by
  rw [robust_two w t ht (by omega)]
  have hj : 1 + ((arcs t (rle w)).length - t) / 2 = 2 := by rw [hp]; omega
  rw [hj]
  apply not_congr
  constructor
  · rintro ⟨A, ⟨hl, hr, hc⟩, hf⟩
    obtain ⟨n, B, eA, cB⟩ := first_true A (by omega)
    obtain ⟨m, C, eB, cC⟩ := first_true B (by omega)
    have hC := none_of_zero C (by omega)
    obtain ⟨L, x, R, e, hL, hR⟩ := split_at n B (arcs t (rle w)) (by rw [← hl, eA]; simp; omega)
    obtain ⟨M, y, R', e', hM, hR'⟩ := split_at m C R (by rw [hR, eB]; simp; omega)
    have hpos := arcs_pos w t
    have hx : 0 < x := hpos x (by rw [e]; simp)
    have hy : 0 < y := hpos y (by rw [e, e']; simp)
    rw [e, eA, ← hL, flagged_first, eB, e', ← hM, flagged_first, hC, ← hR', flagged_none] at hf
    have hx1 : x = 1 := by omega
    have hy1 : y = 1 := by omega
    refine ⟨L, M, R', by rw [e, e', hx1, hy1], ?_, ?_⟩
    · intro hM0
      rw [hM0] at hM
      simp at hM
      rw [eA, eB, ← hM] at hr
      exact not_spaced_double n false C hr.1
    · apply Classical.byContradiction
      intro hn
      have hL0 : L = [] := Classical.byContradiction (fun k => hn (Or.inl k))
      have hR0 : R' = [] := Classical.byContradiction (fun k => hn (Or.inr k))
      rw [hL0] at hL
      rw [hR0] at hR'
      simp at hL hR'
      have hC0 : C = [] := List.eq_nil_of_length_eq_zero hR'.symm
      have h2 := hr.2
      rw [eA, eB, hC0, ← hL] at h2
      have hlast : (List.replicate 0 false ++ true :: (List.replicate m false ++ [true])).getLastD false = true := by
        rw [lastD_append, List.getLastD_cons, lastD_true]
      rw [hlast] at h2
      simp at h2
  · rintro ⟨L, M, R, e, hM, hLR⟩
    obtain ⟨b, hb⟩ : ∃ b, M.length = b + 1 := by
      cases M with
      | nil => exact absurd rfl hM
      | cons _ M => exact ⟨M.length, rfl⟩
    have hLR' : 1 ≤ L.length + R.length := by
      rcases hLR with h | h
      · cases L with
        | nil => exact absurd rfl h
        | cons _ _ => simp <;> omega
      · cases R with
        | nil => exact absurd rfl h
        | cons _ _ => simp <;> omega
    refine ⟨List.replicate L.length false ++ true :: (List.replicate M.length false ++ true ::
      List.replicate R.length false), ⟨by rw [e]; simp <;> omega, ?_, ?_⟩, ?_⟩
    · rw [hb]; exact ring_two _ _ _ hLR'
    · rw [chosen_append, chosen_none]; simp [chosen, chosen_append, chosen_none]
    · rw [e, flagged_first]
      rw [flagged_first, flagged_none]
      omega

/-- The number of stretches has the parity of the target once it reaches the target. -/
theorem arcs_parity (w : Word) (t : Nat) (hp : t ≤ (arcs t (rle w)).length) :
    (arcs t (rle w)).length % 2 = t % 2 := by
  cases w with
  | nil =>
    have : (arcs t (rle [])).length = 0 := by simp [arcs, rle, pooled]
    omega
  | cons a w =>
    rw [arcs_length]
    exact marks_parity a w t

/-! ## 6. The classification in one statement -/

/-- **The radius-two classification.** For a target `t ≥ 2`, a word keeps `t` runs under every loss
of at most two signs exactly when it has at least `t + 4` stretches, or exactly `t` stretches each
of at least three signs, or exactly `t + 2` stretches and no twins. -/
theorem radius_two (w : Word) (t : Nat) (ht : 2 ≤ t) :
    Robust w t 2 ↔
      t + 4 ≤ (arcs t (rle w)).length ∨
      ((arcs t (rle w)).length = t ∧ ∀ x ∈ arcs t (rle w), 3 ≤ x) ∨
      ((arcs t (rle w)).length = t + 2 ∧ ¬ Twins (arcs t (rle w))) := by
  by_cases h0 : (arcs t (rle w)).length < t
  · have := two_below w t ht h0
    constructor
    · intro h; exact absurd h this
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
  · have hpar := arcs_parity w t (by omega)
    by_cases h1 : (arcs t (rle w)).length = t
    · rw [two_equal w t ht h1]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨h1, h⟩)
      · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · omega
        · exact h
        · omega
    · by_cases h2 : (arcs t (rle w)).length = t + 2
      · rw [two_plus w t ht h2]
        constructor
        · intro h; exact Or.inr (Or.inr ⟨h2, h⟩)
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · omega
          · omega
          · exact h
      · have h4 : t + 4 ≤ (arcs t (rle w)).length := by omega
        have := two_wide w t ht h4
        constructor
        · intro _; exact Or.inl h4
        · intro _; exact this

/-- **The same, counted in marks.** By N1 (`arcs_length`) the number of stretches is the number of
marked gaps of the word for the target `t`. -/
theorem radius_two_marks (w : Word) (t : Nat) (ht : 2 ≤ t) :
    Robust w t 2 ↔
      t + 4 ≤ chosen (marks (odd t) w) ∨
      (chosen (marks (odd t) w) = t ∧ ∀ x ∈ arcs t (rle w), 3 ≤ x) ∨
      (chosen (marks (odd t) w) = t + 2 ∧ ¬ Twins (arcs t (rle w))) := by
  rw [← arcs_length w t]
  exact radius_two w t ht

/-! ## 7. Examples

`A` is `true` and `B` is `false`. Each class is shown on a word, with the stretches and the cost
computed by `decide` from the definitions, and the theorems applied to the same word. -/

-- p = t: A A A B B B at target 2. Stretches 3, 3. The cost is 3, so the test at 2 passes.
example : arcs 2 (rle [true, true, true, false, false, false]) = [3, 3] := by decide
set_option maxRecDepth 20000 in
example : cost 2 [true, true, true, false, false, false] = 3 := by decide
example : Robust [true, true, true, false, false, false] 2 2 :=
  (two_equal _ 2 (Nat.le_refl 2) (by decide)).mpr (by decide)

-- p = t with a short stretch: A A B B B B at target 2. Stretches 2, 4. Fails, at cost 2.
example : arcs 2 (rle [true, true, false, false, false, false]) = [2, 4] := by decide
set_option maxRecDepth 20000 in
example : cost 2 [true, true, false, false, false, false] = 2 := by decide
example : ¬ Robust [true, true, false, false, false, false] 2 2 := fun h =>
  absurd ((two_equal _ 2 (Nat.le_refl 2) (by decide)).mp h 2 (by decide)) (by decide)

-- p = t + 2 with twins: A B B A B B at target 2. Stretches 1, 2, 1, 2. The two single stretches are
-- not neighbours, so two removals leave one letter. Fails, at cost 2.
example : arcs 2 (rle [true, false, false, true, false, false]) = [1, 2, 1, 2] := by decide
set_option maxRecDepth 20000 in
example : cost 2 [true, false, false, true, false, false] = 2 := by decide
example : Twins [1, 2, 1, 2] := ⟨[], [2], [2], rfl, by simp, Or.inr (by simp)⟩
example : ¬ Robust [true, false, false, true, false, false] 2 2 := fun h =>
  (two_plus _ 2 (Nat.le_refl 2) (by decide)).mp h (by
    have e : arcs 2 (rle [true, false, false, true, false, false]) = [1, 2, 1, 2] := by decide
    rw [e]; exact ⟨[], [2], [2], rfl, by simp, Or.inr (by simp)⟩)

-- The wraparound: A B B A A B at target 2. Stretches 1, 2, 2, 1. The two single stretches are the
-- first and the last, neighbours on the circle, so they are not twins. The cost is 3 and the test
-- passes; the classification then says there are no twins.
example : arcs 2 (rle [true, false, false, true, true, false]) = [1, 2, 2, 1] := by decide
set_option maxRecDepth 20000 in
example : cost 2 [true, false, false, true, true, false] = 3 := by decide
set_option maxRecDepth 20000 in
example : ¬ Twins [1, 2, 2, 1] := by
  have hr : Robust [true, false, false, true, true, false] 2 2 :=
    (robust_iff_lt _ 2 2 (by decide)).mpr (by decide)
  have e : arcs 2 (rle [true, false, false, true, true, false]) = [1, 2, 2, 1] := by decide
  have := (two_plus _ 2 (Nat.le_refl 2) (by decide)).mp hr
  rwa [e] at this

-- p = t + 2 without twins, from Review 04: A B A B B A at target 2. Pooled stretches 2, 1, 1, 2.
example : arcs 2 (rle [true, false, true, false, false, true]) = [2, 1, 1, 2] := by decide
set_option maxRecDepth 20000 in
example : cost 2 [true, false, true, false, false, true] = 3 := by decide

-- t + 4 ≤ p: A B A B A B at target 2. Six stretches of one sign. Passes, at cost 3.
example : arcs 2 (rle [true, false, true, false, true, false]) = [1, 1, 1, 1, 1, 1] := by decide
set_option maxRecDepth 20000 in
example : cost 2 [true, false, true, false, true, false] = 3 := by decide
example : Robust [true, false, true, false, true, false] 2 2 := two_wide _ 2 (Nat.le_refl 2) (by decide)

-- An odd target, with pooling: A A B A B B at target 3. Runs 2, 1, 1, 2; the last run joins the
-- first, so the stretches are 4, 1, 1 and p = 3 = t. A stretch of one sign: the test fails.
example : arcs 3 (rle [true, true, false, true, false, false]) = [4, 1, 1] := by decide
example : ¬ Robust [true, true, false, true, false, false] 3 2 := fun h =>
  absurd ((two_equal _ 3 (by decide) (by decide)).mp h 1 (by decide)) (by decide)

end QuillTwo

#print axioms QuillTwo.arcs_pos
#print axioms QuillTwo.cost_le_iff
#print axioms QuillTwo.robust_two
#print axioms QuillTwo.two_below
#print axioms QuillTwo.two_equal
#print axioms QuillTwo.two_plus
#print axioms QuillTwo.two_wide
#print axioms QuillTwo.arcs_parity
#print axioms QuillTwo.radius_two
#print axioms QuillTwo.radius_two_marks
