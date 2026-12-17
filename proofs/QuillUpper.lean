/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
The upper branch with at least t + 4 marks.
-/
import QuillCount
open PaperII QuillCircle QuillGaps QuillMarks QuillCount

namespace QuillUpper

/-! ## 1. Counting along a list -/

open Classical in
/-- 1 if the proposition holds, else 0. -/
noncomputable def ind (p : Prop) : Nat := if p then 1 else 0

theorem ind_of {p : Prop} (h : p) : ind p = 1 := by
  unfold ind; simp [h]

theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by
  unfold ind; simp [h]

/-- Two disjoint cases that together make up r. -/
theorem ind_sum {p q r : Prop} (hp : p → r) (hq : q → r) (hpq : ¬ (p ∧ q)) (hr : r → p ∨ q) :
    ind p + ind q = ind r := by
  by_cases h1 : p
  · have h2 : ¬ q := fun h2 => hpq ⟨h1, h2⟩
    rw [ind_of h1, ind_of_not h2, ind_of (hp h1)]
  · by_cases h2 : q
    · rw [ind_of_not h1, ind_of h2, ind_of (hq h2)]
    · have h3 : ¬ r := fun h3 => (hr h3).elim h1 h2
      rw [ind_of_not h1, ind_of_not h2, ind_of_not h3]

open Classical in
/-- The number of entries of `L` satisfying `P`, counted with repeats. -/
noncomputable def cnt {α : Type} (P : α → Prop) (L : List α) : Nat :=
  (L.filter (fun x => decide (P x))).length

theorem cnt_nil {α : Type} (P : α → Prop) : cnt P [] = 0 := rfl

theorem cnt_cons {α : Type} (P : α → Prop) (x : α) (L : List α) :
    cnt P (x :: L) = ind (P x) + cnt P L := by
  unfold cnt
  by_cases h : P x
  · rw [ind_of h]; simp [List.filter_cons, h]; omega
  · rw [ind_of_not h]; simp [List.filter_cons, h]

theorem cnt_append {α : Type} (P : α → Prop) (L M : List α) :
    cnt P (L ++ M) = cnt P L + cnt P M := by
  induction L with
  | nil => simp [cnt_nil]
  | cons x L ih => rw [List.cons_append, cnt_cons, cnt_cons, ih]; omega

theorem cnt_map {α β : Type} (P : β → Prop) (f : α → β) (L : List α) :
    cnt P (L.map f) = cnt (fun x => P (f x)) L := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.map_cons, cnt_cons, cnt_cons, ih]

theorem cnt_congr {α : Type} (P Q : α → Prop) (L : List α) (h : ∀ x ∈ L, (P x ↔ Q x)) :
    cnt P L = cnt Q L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [cnt_cons, cnt_cons, propext (h x List.mem_cons_self)]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem cnt_false {α : Type} (L : List α) : cnt (fun _ => False) L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [cnt_cons, ih, ind_of_not (fun h => h)]

theorem cnt_add {α : Type} (P Q R : α → Prop) (L : List α)
    (h : ∀ x ∈ L, ind (P x) + ind (Q x) = ind (R x)) : cnt P L + cnt Q L = cnt R L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [cnt_cons, cnt_cons, cnt_cons, ← h x List.mem_cons_self]
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Words of length m + 1 split by their first sign. -/
theorem cnt_succ (P : List Bool → Prop) (m : Nat) :
    cnt P (allWords (m + 1)) =
      cnt (fun v => P (false :: v)) (allWords m) + cnt (fun v => P (true :: v)) (allWords m) := by
  show cnt P ((allWords m).map (List.cons false) ++ (allWords m).map (List.cons true)) = _
  rw [cnt_append, cnt_map, cnt_map]

/-- The counts of Lean 05 are counts in this sense. -/
theorem countGood_cnt (n t : Nat) : countGood n t = cnt (Good t) (allWords n) := rfl

/-! ## 2. The three branches of Good -/

/-- The upper branch: T ≥ t + 4 and T has the parity of t. -/
def Upper (t : Nat) (G : List Bool) : Prop := chosen G % 2 = t % 2 ∧ t + 4 ≤ chosen G

/-- The branch T = t (its parity condition holds by itself). -/
def Low (t : Nat) (G : List Bool) : Prop := chosen G = t ∧ ¬ Close G

/-- The branch T = t + 2 (its parity condition holds by itself). -/
def Mid (t : Nat) (G : List Bool) : Prop := chosen G = t + 2 ∧ ¬ TwoPairs G

theorem good_iff (t : Nat) (G : List Bool) : Good t G ↔ Upper t G ∨ Low t G ∨ Mid t G := by
  unfold Good Upper Low Mid
  constructor
  · rintro ⟨hp, h | h | h⟩
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨hp, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨hp, Or.inl h⟩
    · exact ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨by omega, Or.inr (Or.inr ⟨h1, h2⟩)⟩

theorem branches_disjoint (t : Nat) (G : List Bool) :
    ¬ (Upper t G ∧ Low t G) ∧ ¬ (Upper t G ∧ Mid t G) ∧ ¬ (Low t G ∧ Mid t G) := by
  unfold Upper Low Mid
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> omega

noncomputable def countUpper (n t : Nat) : Nat := cnt (Upper t) (allWords n)
noncomputable def countLow (n t : Nat) : Nat := cnt (Low t) (allWords n)
noncomputable def countMid (n t : Nat) : Nat := cnt (Mid t) (allWords n)

/-- **The split.** The good gap lists of length n are counted branch by branch. -/
theorem split (n t : Nat) : countGood n t = countUpper n t + countLow n t + countMid n t := by
  have hd := branches_disjoint t
  have h1 : countLow n t + countMid n t = cnt (fun G => Low t G ∨ Mid t G) (allWords n) :=
    cnt_add _ _ _ _ (fun G _ => ind_sum Or.inl Or.inr (hd G).2.2 id)
  have h2 : countUpper n t + cnt (fun G => Low t G ∨ Mid t G) (allWords n) = countGood n t := by
    rw [countGood_cnt]
    refine cnt_add _ _ _ _ (fun G _ => ind_sum ?_ ?_ ?_ ?_)
    · intro h; exact (good_iff t G).mpr (Or.inl h)
    · intro h; exact (good_iff t G).mpr (Or.inr h)
    · rintro ⟨hu, hl | hm⟩
      · exact (hd G).1 ⟨hu, hl⟩
      · exact (hd G).2.1 ⟨hu, hm⟩
    · intro h; exact (good_iff t G).mp h
  omega

theorem split_stated (n t : Nat) (_hn : 1 ≤ n) (_ht : 2 ≤ t) :
    countGood n t = countUpper n t + countLow n t + countMid n t :=
  split n t

/-! ## 3. Binomial coefficients and finite sums -/

/-- Binomial coefficients by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

/-- `sumBelow f K` = f 0 + f 1 + ... + f (K - 1); it is 0 when K = 0. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sumBelow f K + f K

/-- The right-hand side as Michael stated it: the sum of choose (n - 1) i over the natural i with
i + t + 4 ≤ n. Every such i is below n (upper_range), so summing i = 0, ..., n - 1 and dropping
the rest misses none. -/
def upperSum (n t : Nat) : Nat :=
  sumBelow (fun i => if i + t + 4 ≤ n then choose (n - 1) i else 0) n

theorem upper_range (n t i : Nat) (h : i + t + 4 ≤ n) : i < n := by omega

theorem sumBelow_congr (f g : Nat → Nat) (K : Nat) (h : ∀ i, i < K → f i = g i) :
    sumBelow f K = sumBelow g K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show sumBelow f K + f K = sumBelow g K + g K
    rw [ih (fun i hi => h i (by omega)), h K (by omega)]

theorem sumBelow_cut (f : Nat → Nat) (K : Nat) :
    ∀ N, sumBelow (fun i => if i < K then f i else 0) N = sumBelow f (min K N)
  | 0 => by simp [sumBelow]
  | N + 1 => by
    show sumBelow _ N + (if N < K then f N else 0) = _
    rw [sumBelow_cut f K N]
    by_cases h : N < K
    · rw [if_pos h, Nat.min_eq_right (by omega : N + 1 ≤ K), Nat.min_eq_right (by omega : N ≤ K)]
      rfl
    · rw [if_neg h, Nat.min_eq_left (by omega : K ≤ N + 1), Nat.min_eq_left (by omega : K ≤ N)]
      rfl

/-! ## 4. Words by their number of `true` entries -/

theorem chosen_false (v : List Bool) : chosen (false :: v) = chosen v := by simp [chosen]
theorem chosen_true (v : List Bool) : chosen (true :: v) = chosen v + 1 := by
  simp [chosen]; omega

theorem chosen_le : ∀ v : List Bool, chosen v ≤ v.length
  | [] => Nat.le_refl 0
  | a :: v => by
    have := chosen_le v
    cases a
    · rw [chosen_false]; simp; omega
    · rw [chosen_true]; simp; omega

theorem chosen_not : ∀ v : List Bool, chosen (v.map not) = v.length - chosen v
  | [] => rfl
  | a :: v => by
    have h1 := chosen_not v
    have h2 := chosen_le v
    cases a
    · rw [List.map_cons, show (!false) = true from rfl, chosen_true, chosen_false, h1]
      simp <;> omega
    · rw [List.map_cons, show (!true) = false from rfl, chosen_true, chosen_false, h1]
      simp <;> omega

theorem len_of_mem {m : Nat} {v : List Bool} (h : v ∈ allWords m) : v.length = m :=
  (mem_allWords m v).mp h

/-- Exactly i entries `true`: choose m i words of length m. -/
theorem count_exact : ∀ (m i : Nat), cnt (fun v => chosen v = i) (allWords m) = choose m i
  | 0, i => by
    show cnt _ [[]] = _
    rw [cnt_cons, cnt_nil]
    cases i with
    | zero => rw [ind_of (show chosen [] = 0 from rfl)]; rfl
    | succ k => rw [ind_of_not (by simp [chosen])]; rfl
  | m + 1, i => by
    rw [cnt_succ]
    rw [cnt_congr (fun v => chosen (false :: v) = i) (fun v => chosen v = i) _
      (fun v _ => by dsimp only; rw [chosen_false])]
    rw [count_exact m i]
    cases i with
    | zero =>
      rw [cnt_congr (fun v => chosen (true :: v) = 0) (fun _ => False) _
        (fun v _ => by dsimp only; rw [chosen_true]; simp)]
      rw [cnt_false, choose_zero, choose_zero]
    | succ k =>
      rw [cnt_congr (fun v => chosen (true :: v) = k + 1) (fun v => chosen v = k) _
        (fun v _ => by dsimp only; rw [chosen_true]; constructor <;> intro h <;> omega)]
      rw [count_exact m k]
      show choose m (k + 1) + choose m k = choose m k + choose m (k + 1)
      omega

/-- Fewer than K entries `true`. -/
theorem count_below (m : Nat) : ∀ K : Nat,
    cnt (fun v => chosen v < K) (allWords m) = sumBelow (choose m) K
  | 0 => by
    rw [cnt_congr _ (fun _ => False) _ (fun v _ => by simp)]
    exact cnt_false _
  | K + 1 => by
    have h := cnt_add (fun v => chosen v < K) (fun v => chosen v = K) (fun v => chosen v < K + 1)
      (allWords m) (fun v _ => ind_sum (by omega) (by omega) (by omega) (by omega))
    rw [← h, count_below m K, count_exact]
    rfl

/-- Swapping every entry of every word does not change a count. -/
theorem count_flip : ∀ (m : Nat) (P : List Bool → Prop),
    cnt P (allWords m) = cnt (fun v => P (v.map not)) (allWords m)
  | 0, _ => rfl
  | m + 1, P => by
    rw [cnt_succ, cnt_succ]
    rw [count_flip m (fun v => P (false :: v)), count_flip m (fun v => P (true :: v))]
    show _ = cnt (fun v => P (true :: v.map not)) (allWords m) +
      cnt (fun v => P (false :: v.map not)) (allWords m)
    omega

/-! ## 5. The upper branch -/

/-- First step: one of the two first signs fixes the parity, so a word of length m + 1 in the
upper branch is a word of length m with at least t + 3 marks. -/
theorem upper_step (m t : Nat) :
    countUpper (m + 1) t = cnt (fun v => t + 3 ≤ chosen v) (allWords m) := by
  unfold countUpper
  rw [cnt_succ]
  refine cnt_add _ _ _ _ (fun v _ => ind_sum ?_ ?_ ?_ ?_)
  · intro h; unfold Upper at h; rw [chosen_false] at h; omega
  · intro h; unfold Upper at h; rw [chosen_true] at h; omega
  · rintro ⟨h1, h2⟩; unfold Upper at h1 h2; rw [chosen_false] at h1; rw [chosen_true] at h2
    omega
  · intro h; unfold Upper; rw [chosen_false, chosen_true]
    by_cases hp : chosen v % 2 = t % 2
    · exact Or.inl ⟨hp, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- Second step: at least t + 3 marks among m is at most m - t - 3 marks, by swapping. -/
theorem upper_flip (m t : Nat) :
    cnt (fun v => t + 3 ≤ chosen v) (allWords m) = sumBelow (choose m) (m - (t + 2)) := by
  rw [count_flip, ← count_below]
  apply cnt_congr
  intro v hv
  dsimp only
  rw [chosen_not, len_of_mem hv]
  have := chosen_le v
  rw [len_of_mem hv] at this
  omega

/-- The upper branch, summed from 0 to n - t - 4 (an empty sum when n < t + 4). -/
theorem upper_count_range (n t : Nat) :
    countUpper n t = sumBelow (choose (n - 1)) (n - (t + 3)) := by
  cases n with
  | zero =>
    show cnt _ [[]] = _
    rw [cnt_cons, cnt_nil, ind_of_not (by unfold Upper; simp [chosen]), show 0 - (t + 3) = 0 by omega]
    rfl
  | succ m =>
    rw [upper_step, upper_flip]
    congr 1 <;> omega

/-- **The upper branch, as stated.** For all n and t, the number of labelled gap lists of length
n with T ≥ t + 4 and T of the parity of t is the sum of choose (n - 1) i over the natural i with
i + t + 4 ≤ n. -/
theorem upper_count (n t : Nat) : countUpper n t = upperSum n t := by
  rw [upper_count_range]
  unfold upperSum
  rw [sumBelow_congr (fun i => if i + t + 4 ≤ n then choose (n - 1) i else 0)
      (fun i => if i < n - (t + 3) then choose (n - 1) i else 0) n
      (fun i _ => by
        dsimp only
        by_cases h : i + t + 4 ≤ n
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)])]
  rw [sumBelow_cut, Nat.min_eq_left (by omega)]

theorem upper_count_stated (n t : Nat) (_hn : 1 ≤ n) (_ht : 2 ≤ t) :
    countUpper n t = upperSum n t :=
  upper_count n t

/-- **Empty ranges.** When n < t + 4 no natural i has i + t + 4 ≤ n: the branch is empty and the
sum is 0. This includes n = 0. -/
theorem upper_empty (n t : Nat) (h : n < t + 4) : countUpper n t = 0 ∧ upperSum n t = 0 := by
  have e : n - (t + 3) = 0 := by omega
  have h1 : countUpper n t = 0 := by rw [upper_count_range, e]; rfl
  exact ⟨h1, by rw [← upper_count, h1]⟩

/-- The first non-empty case: n = t + 4 gives the single term choose (t + 3) 0 = 1. -/
theorem upper_first (t : Nat) : countUpper (t + 4) t = 1 := by
  rw [upper_count_range, show t + 4 - (t + 3) = 1 by omega]
  show 0 + choose (t + 4 - 1) 0 = 1
  rfl

/-! ## 6. Examples (by `decide`; `upperSum` and `choose` are computable) -/

example : choose 11 6 = 462 := by decide
example : upperSum 12 2 = 1486 := by decide
example : upperSum 12 3 = 1024 := by decide
example : upperSum 10 2 = 256 := by decide
example : upperSum 7 3 = 1 := by decide
example : upperSum 6 3 = 0 := by decide

end QuillUpper

#print axioms QuillUpper.good_iff
#print axioms QuillUpper.branches_disjoint
#print axioms QuillUpper.split
#print axioms QuillUpper.split_stated
#print axioms QuillUpper.count_exact
#print axioms QuillUpper.count_below
#print axioms QuillUpper.count_flip
#print axioms QuillUpper.upper_step
#print axioms QuillUpper.upper_flip
#print axioms QuillUpper.upper_count_range
#print axioms QuillUpper.upper_count
#print axioms QuillUpper.upper_count_stated
#print axioms QuillUpper.upper_empty
#print axioms QuillUpper.upper_first
