/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
The minimum deletion cost for failure of the circular test.
-/
import QuillCircle
open PaperII QuillCircle

namespace QuillCost

/-! ## 1. The cost, from the deletion problem alone -/

/-- Every sublist of a word, once for each choice of kept positions. -/
def subs : Word → List Word
  | [] => [[]]
  | a :: w => subs w ++ (subs w).map (List.cons a)

theorem mem_subs : ∀ (w v : Word), v ∈ subs w ↔ v.Sublist w
  | [], v => by simp [subs]
  | a :: w, v => by
    simp only [subs, List.mem_append, List.mem_map, mem_subs w, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨r, hr, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, rfl, hr⟩
    · rintro (h | ⟨r, rfl, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, rfl⟩

/-- The greatest length in a list of words, 0 for the empty list. -/
def longest : List Word → Nat
  | [] => 0
  | v :: L => max v.length (longest L)

theorem le_longest : ∀ (L : List Word) (v : Word), v ∈ L → v.length ≤ longest L
  | [], v, h => by simp at h
  | u :: L, v, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_longest L v h) (Nat.le_max_right _ _)

theorem longest_mem : ∀ (L : List Word), L ≠ [] → ∃ v ∈ L, v.length = longest L
  | [], h => absurd rfl h
  | u :: L, _ => by
    by_cases hL : L = []
    · subst hL; exact ⟨u, by simp, by simp [longest]⟩
    · obtain ⟨v, hv, he⟩ := longest_mem L hL
      by_cases c : longest L ≤ u.length
      · exact ⟨u, by simp, by simp [longest]; omega⟩
      · exact ⟨v, List.mem_cons_of_mem u hv, by simp [longest]; omega⟩

/-- The sublists of `w` with fewer than `t` runs. -/
def low (t : Nat) (w : Word) : List Word := (subs w).filter (fun v => decide (runs v < t))

/-- The cost D_t(w): how many letters must go before fewer than `t` runs can be left. -/
def cost (t : Nat) (w : Word) : Nat := w.length - longest (low t w)

/-- Some sublist with fewer than `t` runs has lost at most `q` letters. -/
def Fails (w : Word) (t q : Nat) : Prop :=
  ∃ v : Word, v.Sublist w ∧ runs v < t ∧ w.length ≤ v.length + q

theorem mem_low (t : Nat) (w v : Word) : v ∈ low t w ↔ v.Sublist w ∧ runs v < t := by
  simp [low, mem_subs]

theorem not_robust_iff (w : Word) (t q : Nat) : ¬ Robust w t q ↔ Fails w t q := by
  unfold Robust Fails
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro v hv hl
    apply Nat.le_of_not_lt
    intro hlt
    exact hne ⟨v, hv, hlt, hl⟩
  · rintro ⟨v, hv, hlt, hl⟩ h
    have := h v hv hl
    omega

theorem fails_iff (w : Word) (t q : Nat) (ht : 1 ≤ t) : Fails w t q ↔ cost t w ≤ q := by
  unfold cost
  constructor
  · rintro ⟨v, hv, hlt, hl⟩
    have := le_longest _ v ((mem_low t w v).mpr ⟨hv, hlt⟩)
    omega
  · intro h
    have hne : low t w ≠ [] := by
      intro e
      have hm : ([] : Word) ∈ low t w :=
        (mem_low t w []).mpr ⟨List.nil_sublist w, by simp [runs]; omega⟩
      rw [e] at hm
      simp at hm
    obtain ⟨v, hv, he⟩ := longest_mem _ hne
    obtain ⟨hs, hlt⟩ := (mem_low t w v).mp hv
    have hle := hs.length_le
    exact ⟨v, hs, hlt, by omega⟩

/-- The cost is attained: some sublist with fewer than `t` runs has lost exactly that many. -/
theorem cost_fails (w : Word) (t : Nat) (ht : 1 ≤ t) : Fails w t (cost t w) :=
  (fails_iff w t _ ht).mpr (Nat.le_refl _)

/-- The cost is the least such budget. -/
theorem cost_least (w : Word) (t q : Nat) (ht : 1 ≤ t) (h : Fails w t q) : cost t w ≤ q :=
  (fails_iff w t q ht).mp h

/-- **Target 1.** The removal test passes at budget `q` exactly when `q` is below the cost. -/
theorem robust_iff_lt (w : Word) (t q : Nat) (ht : 1 ≤ t) : Robust w t q ↔ q < cost t w := by
  have h := fails_iff w t q ht
  have g := not_robust_iff w t q
  constructor
  · intro hr
    apply Nat.lt_of_not_le
    intro hc
    exact g.mpr (h.mpr hc) hr
  · intro hq
    apply Classical.byContradiction
    intro hn
    have := h.mp (g.mp hn)
    omega

/-- **Definition, in the packet's second form.** The cost is the least budget at which the removal
test fails. -/
theorem cost_least_failing (w : Word) (t : Nat) (ht : 1 ≤ t) :
    ¬ Robust w t (cost t w) ∧ ∀ q : Nat, ¬ Robust w t q → cost t w ≤ q := by
  refine ⟨?_, ?_⟩
  · rw [robust_iff_lt w t _ ht]
    exact Nat.lt_irrefl _
  · intro q hq
    rw [robust_iff_lt w t q ht] at hq
    exact Nat.le_of_not_lt hq

/-! ## 2. Masks on the circle: the all-false mask, and turning one selection off -/

theorem chosen_none : ∀ p : Nat, chosen (List.replicate p false) = 0
  | 0 => rfl
  | p + 1 => by simp [List.replicate_succ, chosen, chosen_none p]

theorem flagged_none : ∀ (xs : List Nat) (p : Nat), flagged xs (List.replicate p false) = 0
  | [], p => by cases p <;> rfl
  | _ :: xs, 0 => rfl
  | _ :: xs, p + 1 => by simp [List.replicate_succ, flagged, flagged_none xs p]

theorem spaced_none : ∀ (b : Bool) (p : Nat), Spaced b (List.replicate p false)
  | _, 0 => trivial
  | _, p + 1 => ⟨fun _ => rfl, spaced_none false p⟩

theorem ring_none (p : Nat) : Ring (List.replicate p false) := by
  refine ⟨spaced_none false p, ?_⟩
  cases p <;> simp [List.replicate_succ]

/-- Turn the first selected entry off. -/
def unpick : List Bool → List Bool
  | [] => []
  | a :: A => if a then false :: A else false :: unpick A

theorem unpick_length : ∀ A : List Bool, (unpick A).length = A.length
  | [] => rfl
  | a :: A => by cases a <;> simp [unpick, unpick_length A]

theorem unpick_chosen : ∀ A : List Bool, chosen (unpick A) + 1 = chosen A ∨ chosen A = 0
  | [] => Or.inr rfl
  | a :: A => by
    cases a
    · rcases unpick_chosen A with h | h
      · left; simp [unpick, chosen]; omega
      · right; simp [chosen, h]
    · left; simp [unpick, chosen]; omega

theorem unpick_flagged : ∀ (xs : List Nat) (A : List Bool), flagged xs (unpick A) ≤ flagged xs A
  | [], A => by cases A <;> simp [unpick, flagged] <;> split <;> simp [flagged]
  | x :: xs, [] => by simp [unpick, flagged]
  | x :: xs, a :: A => by
    have ih := unpick_flagged xs A
    cases a <;> simp [unpick, flagged] <;> omega

theorem unpick_spaced : ∀ (b : Bool) (A : List Bool), Spaced b A → Spaced b (unpick A)
  | _, [], h => h
  | b, a :: A, h => by
    cases a
    · exact ⟨fun _ => rfl, unpick_spaced false A h.2⟩
    · exact ⟨fun _ => rfl, spaced_mono (by simp) h.2⟩

theorem unpick_head : ∀ A : List Bool, (unpick A).headD false = false
  | [] => rfl
  | a :: A => by cases a <;> rfl

theorem unpick_ring (A : List Bool) (h : Ring A) : Ring (unpick A) :=
  ⟨unpick_spaced false A h.1, by rw [unpick_head]; rfl⟩

/-- Turn selected entries off until exactly `j` remain. -/
theorem thin_down (xs : List Nat) (j : Nat) :
    ∀ (k : Nat) (A : List Bool), Ring A → chosen A = j + k →
      ∃ B : List Bool, B.length = A.length ∧ Ring B ∧ chosen B = j ∧ flagged xs B ≤ flagged xs A
  | 0, A, hr, hc => ⟨A, rfl, hr, hc, Nat.le_refl _⟩
  | k + 1, A, hr, hc => by
    have hu : chosen (unpick A) = j + k := by
      rcases unpick_chosen A with h | h <;> omega
    obtain ⟨B, hl, hb, hcb, hf⟩ := thin_down xs j k (unpick A) (unpick_ring A hr) hu
    exact ⟨B, by rw [hl, unpick_length], hb, hcb, Nat.le_trans hf (unpick_flagged xs A)⟩

/-! ## 3. The minimum on the circle -/

/-- A mask of the right length, with no two neighbours on the circle, selecting exactly `j`. -/
def Admissible (p j : Nat) (A : List Bool) : Prop := A.length = p ∧ Ring A ∧ chosen A = j

/-- **Target 2, below the threshold.** Fewer stretches than the target: nothing need go. -/
theorem cost_below (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : (arcs t (rle w)).length < t) :
    cost t w = 0 := by
  have hf : ¬ Robust w t 0 := by
    rw [circle_fails w t 0 ht]
    refine ⟨List.replicate (arcs t (rle w)).length false, by simp, ring_none _, ?_, ?_⟩
    · rw [flagged_none]; exact Nat.le_refl 0
    · rw [chosen_none]; omega
  have h := robust_iff_lt w t 0 (by omega)
  apply Nat.eq_zero_of_not_pos
  intro hpos
  exact hf (h.mpr hpos)

/-- **Target 2, optimality.** No admissible mask costs less than the cost of the word. -/
theorem cost_optimal (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : t ≤ (arcs t (rle w)).length) :
    ∀ A : List Bool, Admissible (arcs t (rle w)).length (1 + ((arcs t (rle w)).length - t) / 2) A →
      cost t w ≤ flagged (arcs t (rle w)) A := by
  intro A ⟨hl, hr, hc⟩
  have hf : ¬ Robust w t (flagged (arcs t (rle w)) A) := by
    rw [circle_fails w t _ ht]
    exact ⟨A, hl, hr, Nat.le_refl _, by omega⟩
  have h := robust_iff_lt w t (flagged (arcs t (rle w)) A) (by omega)
  apply Nat.le_of_not_lt
  intro hlt
  exact hf (h.mpr hlt)

/-- **Target 2, attainment.** Some admissible mask costs exactly the cost of the word. -/
theorem cost_attained (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : t ≤ (arcs t (rle w)).length) :
    ∃ A : List Bool, Admissible (arcs t (rle w)).length (1 + ((arcs t (rle w)).length - t) / 2) A ∧
      flagged (arcs t (rle w)) A = cost t w := by
  have hn : ¬ Robust w t (cost t w) := by
    rw [robust_iff_lt w t _ (by omega)]
    exact Nat.lt_irrefl _
  rw [circle_fails w t _ ht] at hn
  obtain ⟨A, hl, hr, hq, hlt⟩ := hn
  have hj : 1 + ((arcs t (rle w)).length - t) / 2 ≤ chosen A := by omega
  obtain ⟨B, hbl, hb, hbc, hbf⟩ := thin_down (arcs t (rle w)) (1 + ((arcs t (rle w)).length - t) / 2)
    (chosen A - (1 + ((arcs t (rle w)).length - t) / 2)) A hr (by omega)
  have hadm : Admissible (arcs t (rle w)).length (1 + ((arcs t (rle w)).length - t) / 2) B :=
    ⟨by rw [hbl, hl], hb, hbc⟩
  have hopt := cost_optimal w t ht hp B hadm
  exact ⟨B, hadm, by omega⟩

/-- **Target 2, both halves together.** The cost is the minimum over admissible masks. -/
theorem cost_minimum (w : Word) (t : Nat) (ht : 2 ≤ t) (hp : t ≤ (arcs t (rle w)).length) :
    (∃ A : List Bool, Admissible (arcs t (rle w)).length (1 + ((arcs t (rle w)).length - t) / 2) A ∧
      flagged (arcs t (rle w)) A = cost t w) ∧
    (∀ A : List Bool, Admissible (arcs t (rle w)).length (1 + ((arcs t (rle w)).length - t) / 2) A →
      cost t w ≤ flagged (arcs t (rle w)) A) :=
  ⟨cost_attained w t ht hp, cost_optimal w t ht hp⟩

/-! ## 4. Acceptance examples, checked by the kernel

`A` is `true` and `B` is `false`. The values of `cost` are computed from its definition, that is by
listing sublists. The masks are checked against `Admissible` by deciding it. -/

instance decSpaced : ∀ (b : Bool) (A : List Bool), Decidable (Spaced b A)
  | _, [] => isTrue trivial
  | b, a :: A =>
    match decSpaced a A with
    | isTrue h => if hb : b = true → a = false then isTrue ⟨hb, h⟩ else isFalse (fun k => hb k.1)
    | isFalse h => isFalse (fun k => h k.2)

instance (A : List Bool) : Decidable (Ring A) := by unfold Ring; infer_instance

instance (p j : Nat) (A : List Bool) : Decidable (Admissible p j A) := by
  unfold Admissible; infer_instance

-- The five expectations of the packet.
example : cost 2 [] = 0 := by decide
example : cost 3 [true, true] = 0 := by decide
example : cost 2 [true, true, false, false] = 2 := by decide
set_option maxRecDepth 20000 in
example : cost 3 [true, true, false, true, false, false] = 1 := by decide
example : cost 2 [true, false, true, false] = 2 := by decide

-- Zero: the empty word has no stretch, so p = 0 < t.
example : (arcs 2 (rle [])).length = 0 := by decide

-- Below the threshold: one run, one stretch, fewer than 3.
example : arcs 3 (rle [true, true]) = [2] := by decide

-- p = t: two stretches at target 2, j = 1. The mask selecting the first stretch attains 2.
example : arcs 2 (rle [true, true, false, false]) = [2, 2] := by decide
example : Admissible 2 1 [true, false] ∧ flagged [2, 2] [true, false] = 2 := by decide

-- The odd-target pooling case: at target 3 the last run joins the first, p = t = 3, j = 1, and a
-- stretch of one letter attains 1.
example : arcs 3 (rle [true, true, false, true, false, false]) = [4, 1, 1] := by decide
example : Admissible 3 1 [false, true, false] ∧ flagged [4, 1, 1] [false, true, false] = 1 := by
  decide

-- A wraparound constraint that changes the value. A B B B A A A B at target 2: stretches 1, 3, 3, 1,
-- p = 4, j = 2. On a line the two stretches of one letter could be taken together for 2. On the
-- circle they are neighbours, the mask is not admissible, and the cost is 4.
example : arcs 2 (rle [true, false, false, false, true, true, true, false]) = [1, 3, 3, 1] := by decide
example : ¬ Admissible 4 2 [true, false, false, true] := by decide
example : flagged [1, 3, 3, 1] [true, false, false, true] = 2 := by decide
example : Admissible 4 2 [true, false, true, false] ∧ flagged [1, 3, 3, 1] [true, false, true, false] = 4 := by
  decide
set_option maxRecDepth 20000 in
example : cost 2 [true, false, false, false, true, true, true, false] = 4 := by decide

-- Alternating A B A B at target 2: four stretches of one letter, j = 2, cost 2.
example : arcs 2 (rle [true, false, true, false]) = [1, 1, 1, 1] := by decide
example : Admissible 4 2 [true, false, true, false] ∧ flagged [1, 1, 1, 1] [true, false, true, false] = 2 := by
  decide

end QuillCost

#print axioms QuillCost.robust_iff_lt
#print axioms QuillCost.fails_iff
#print axioms QuillCost.cost_fails
#print axioms QuillCost.cost_least
#print axioms QuillCost.cost_least_failing
#print axioms QuillCost.cost_below
#print axioms QuillCost.cost_attained
#print axioms QuillCost.cost_optimal
#print axioms QuillCost.cost_minimum
