/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Blocking sets for deleting runs.
-/
import PaperII
open PaperII

/-- Empty the slots flagged true. Flags beyond the list are ignored. Slots beyond the flags are kept. -/
def emptied : List Nat → List Bool → List Nat
  | a :: xs, s :: S => (if s then 0 else a) :: emptied xs S
  | xs, [] => xs
  | [], _ :: _ => []

/-- Number of readings in the flagged slots. -/
def flagged : List Nat → List Bool → Nat
  | a :: xs, s :: S => (if s then a else 0) + flagged xs S
  | _, _ => 0

namespace BlockingSets

/-! ## 1. How `emptied` and `flagged` compute -/

@[simp] theorem emptied_cons_cons (a : Nat) (xs : List Nat) (s : Bool) (S : List Bool) :
    emptied (a :: xs) (s :: S) = (if s then 0 else a) :: emptied xs S := rfl

@[simp] theorem emptied_no_flags (xs : List Nat) : emptied xs [] = xs := by
  cases xs <;> rfl

@[simp] theorem emptied_no_slots (S : List Bool) : emptied [] S = [] := by
  cases S <;> rfl

@[simp] theorem flagged_cons_cons (a : Nat) (xs : List Nat) (s : Bool) (S : List Bool) :
    flagged (a :: xs) (s :: S) = (if s then a else 0) + flagged xs S := rfl

@[simp] theorem flagged_no_flags (xs : List Nat) : flagged xs [] = 0 := by
  cases xs <;> rfl

@[simp] theorem flagged_no_slots (S : List Bool) : flagged [] S = 0 := by
  cases S <;> rfl

/-- Emptying slots is a thinning, whatever the length of the mask. -/
theorem emptied_thins (xs : List Nat) (S : List Bool) : Thins xs (emptied xs S) := by
  induction xs generalizing S with
  | nil => simp [Thins]
  | cons a xs ih =>
    cases S with
    | nil => simpa using thin_refl (a :: xs)
    | cons s S =>
      cases s
      · exact ⟨Nat.le_refl a, ih S⟩
      · exact ⟨Nat.zero_le a, ih S⟩

/-- The readings removed by a mask are exactly the readings in its flagged slots. -/
theorem emptied_sum (xs : List Nat) (S : List Bool) :
    (emptied xs S).sum + flagged xs S = xs.sum := by
  induction xs generalizing S with
  | nil => simp
  | cons a xs ih =>
    cases S with
    | nil => simp
    | cons s S =>
      have h := ih S
      cases s <;> simp <;> omega

/-! ## 2. The run count of an expanded word depends only on which slots are empty -/

/-- Same number of slots, and empty in the same places. -/
def SameZeros : List Nat → List Nat → Prop
  | [], [] => True
  | a :: xs, d :: ys => (a = 0 ↔ d = 0) ∧ SameZeros xs ys
  | _, _ => False

/-- A nonempty slot of the other sign is skipped, whatever its size. An empty slot is skipped too. -/
theorem seek_skip (b : Bool) (a : Nat) (xs : List Nat) :
    seek (!b) (expand b (a :: xs)) = seek (!b) (expand (!b) xs) := by
  simp only [expand, prefix_skip]

/-- The greedy counter, from either starting sign, sees only the pattern of empty slots. -/
theorem seek_same {xs ys : List Nat} (h : SameZeros xs ys) (c b : Bool) :
    seek c (expand b xs) = seek c (expand b ys) := by
  induction xs generalizing ys c b with
  | nil =>
    cases ys with
    | nil => rfl
    | cons d ys => exact absurd h (by simp [SameZeros])
  | cons a xs ih =>
    cases ys with
    | nil => exact absurd h (by simp [SameZeros])
    | cons d ys =>
      obtain ⟨hz, ht⟩ := h
      cases a with
      | zero =>
        have hd : d = 0 := hz.mp rfl
        subst hd
        simp only [expand_zero]
        exact ih ht c (!b)
      | succ a =>
        cases d with
        | zero => exact absurd (hz.mpr rfl) (Nat.succ_ne_zero a)
        | succ d =>
          by_cases e : c = b
          · subst e
            rw [seek_pos, seek_pos]
            exact congrArg (1 + ·) (ih ht (!c) (!c))
          · have e' : c = !b := by cases c <;> cases b <;> simp_all
            subst e'
            rw [seek_skip, seek_skip]
            exact ih ht (!b) (!b)

/-- The run count sees only the pattern of empty slots. -/
theorem runs_same {xs ys : List Nat} (h : SameZeros xs ys) (b : Bool) :
    runs (expand b xs) = runs (expand b ys) := by
  induction xs generalizing ys b with
  | nil =>
    cases ys with
    | nil => rfl
    | cons d ys => exact absurd h (by simp [SameZeros])
  | cons a xs ih =>
    cases ys with
    | nil => exact absurd h (by simp [SameZeros])
    | cons d ys =>
      obtain ⟨hz, ht⟩ := h
      cases a with
      | zero =>
        have hd : d = 0 := hz.mp rfl
        subst hd
        simp only [expand_zero]
        exact ih ht (!b)
      | succ a =>
        cases d with
        | zero => exact absurd (hz.mpr rfl) (Nat.succ_ne_zero a)
        | succ d =>
          rw [runs_pos, runs_pos]
          exact congrArg (1 + ·) (seek_same ht (!b) (!b))

/-! ## 3. The mask of a thinning -/

/-- Flag exactly the slots a thinning has emptied. -/
def mask (ys : List Nat) : List Bool := ys.map (fun y => decide (y = 0))

@[simp] theorem mask_nil : mask [] = [] := rfl

@[simp] theorem mask_cons (d : Nat) (ys : List Nat) :
    mask (d :: ys) = decide (d = 0) :: mask ys := rfl

/-- Emptying the flagged slots of the original leaves the empty-slot pattern of the thinning. -/
theorem mask_same {xs ys : List Nat} (h : Thins xs ys) :
    SameZeros (emptied xs (mask ys)) ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [SameZeros]
    | cons d ys => exact absurd h (by simp [Thins])
  | cons a xs ih =>
    cases ys with
    | nil => exact absurd h (by simp [Thins])
    | cons d ys =>
      obtain ⟨hd, ht⟩ := h
      have hi := ih ht
      cases d with
      | zero => simpa [SameZeros] using hi
      | succ d =>
        have ha : a ≠ 0 := by omega
        simpa [SameZeros, ha] using hi

/-- The mask costs no more than the thinning removed. -/
theorem mask_cost {xs ys : List Nat} (h : Thins xs ys) :
    ys.sum + flagged xs (mask ys) ≤ xs.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons d ys => exact absurd h (by simp [Thins])
  | cons a xs ih =>
    cases ys with
    | nil => exact absurd h (by simp [Thins])
    | cons d ys =>
      obtain ⟨hd, ht⟩ := h
      have hi := ih ht
      cases d with
      | zero => simp; omega
      | succ d => simp; omega

end BlockingSets

/-! ## 4. The identity -/

/-- **Blocking sets.** `m` alternating leads survive every loss of at most `q` readings exactly
when every set of slots whose emptying leaves fewer than `m` runs holds more than `q` readings.
There is no hypothesis on the number of runs, on the slot sizes or on the length of the mask. -/
theorem blocking_sets (b : Bool) (xs : List Nat) (m q : Nat) :
    Robust (expand b xs) m q ↔
      ∀ S : List Bool, runs (expand b (emptied xs S)) < m → q < flagged xs S := by
  rw [robust_expand]
  constructor
  · intro h S hS
    have hs := BlockingSets.emptied_sum xs S
    cases Nat.lt_or_ge q (flagged xs S) with
    | inl hq => exact hq
    | inr hq =>
      have hm := h (emptied xs S) (BlockingSets.emptied_thins xs S) (by omega)
      omega
  · intro h ys ht hsum
    have hr := BlockingSets.runs_same (BlockingSets.mask_same ht) b
    have hc := BlockingSets.mask_cost ht
    cases Nat.lt_or_ge (runs (expand b ys)) m with
    | inr hm => exact hm
    | inl hm =>
      have hq := h (BlockingSets.mask ys) (by omega)
      omega

/-! ## 5. One consequence, outside the agreed statement

The same identity for readings that carry values and an arbitrary eligibility test `p`, through
ChatGPT's `eligible_eq`. This is the form a threshold-by-threshold margin would use. -/

theorem blocking_sets_eligible {α : Type} (p : α → Bool) (b : Bool) (us : List (List α))
    (m q : Nat) :
    Robust (eligible p b us) m q ↔
      ∀ S : List Bool, runs (expand b (emptied (us.map (copies p)) S)) < m →
        q < flagged (us.map (copies p)) S := by
  rw [eligible_eq]
  exact blocking_sets b (us.map (copies p)) m q

#print axioms blocking_sets
#print axioms blocking_sets_eligible
