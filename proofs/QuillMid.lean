/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
The middle branch with exactly t + 2 marks.
-/
import QuillLow
open PaperII QuillCircle QuillGaps QuillMarks QuillCount QuillUpper QuillLow

namespace QuillMid

/-! ## 1. Sums -/

theorem sumBelow_add (f g : Nat → Nat) : ∀ K : Nat,
    sumBelow (fun j => f j + g j) K = sumBelow f K + sumBelow g K
  | 0 => rfl
  | K + 1 => by
    show sumBelow _ K + (f K + g K) = (sumBelow f K + f K) + (sumBelow g K + g K)
    rw [sumBelow_add f g K]; omega

theorem sumBelow_const (c : Nat) : ∀ K : Nat, sumBelow (fun _ => c) K = K * c
  | 0 => by simp [sumBelow]
  | K + 1 => by
    show sumBelow _ K + c = (K + 1) * c
    rw [sumBelow_const c K, Nat.succ_mul]

theorem sumBelow_succ_left (f : Nat → Nat) : ∀ K : Nat,
    sumBelow f (K + 1) = f 0 + sumBelow (fun j => f (j + 1)) K
  | 0 => by simp [sumBelow]
  | K + 1 => by
    show sumBelow f (K + 1) + f (K + 1) = f 0 + (sumBelow (fun j => f (j + 1)) K + f (K + 1))
    rw [sumBelow_succ_left f K]; omega

/-- A sum over j of counts is a sum over the list of the per-entry sums. -/
theorem sum_cnt {α : Type} (Q : Nat → α → Prop) (P : α → Prop) (c K : Nat) :
    ∀ L : List α, (∀ x ∈ L, sumBelow (fun j => ind (Q j x)) K = c * ind (P x)) →
      sumBelow (fun j => cnt (Q j) L) K = c * cnt P L
  | [], _ => by
    rw [cnt_nil, Nat.mul_zero]
    exact (sumBelow_congr _ (fun _ => 0) K (fun j _ => cnt_nil (Q j))).trans
      ((sumBelow_const 0 K).trans (Nat.mul_zero K))
  | x :: L, h => by
    rw [sumBelow_congr (fun j => cnt (Q j) (x :: L)) (fun j => ind (Q j x) + cnt (Q j) L) K
      (fun j _ => cnt_cons (Q j) x L), sumBelow_add, h x List.mem_cons_self,
      sum_cnt Q P c K L (fun y hy => h y (List.mem_cons_of_mem _ hy)), cnt_cons, Nat.mul_add]

/-! ## 2. Rotations -/

/-- Rotation by one place: the first entry moves to the end. -/
def rot1 : List Bool → List Bool
  | [] => []
  | a :: v => v ++ [a]

/-- Rotation by j places. -/
def rotN (j : Nat) (G : List Bool) : List Bool := G.drop j ++ G.take j

theorem rotN_zero (G : List Bool) : rotN 0 G = G := by simp [rotN]

theorem rotN_rot1 (a : Bool) (v : List Bool) (j : Nat) (h : j ≤ v.length) :
    rotN j (rot1 (a :: v)) = rotN (j + 1) (a :: v) := by
  unfold rotN rot1
  rw [List.drop_append_of_le_length h, List.take_append_of_le_length h]
  simp

/-- Counting is unchanged by rotating every list one place. -/
theorem cnt_rot1 (m : Nat) (P : List Bool → Prop) :
    cnt (fun G => P (rot1 G)) (allWords (m + 1)) = cnt P (allWords (m + 1)) := by
  rw [cnt_succ, cnt_snoc]
  rfl

theorem cnt_rotN (n : Nat) : ∀ (j : Nat) (P : List Bool → Prop), j ≤ n →
    cnt (fun G => P (rotN j G)) (allWords n) = cnt P (allWords n)
  | 0, P, _ => cnt_congr _ _ _ (fun G _ => by rw [rotN_zero])
  | j + 1, P, hj => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [cnt_congr (fun G => P (rotN (j + 1) G)) (fun G => P (rotN j (rot1 G))) _
      (fun G hG => by
        have hl := len_of_mem hG
        match G, hl with
        | a :: v, hl =>
          simp at hl
          dsimp only
          rw [rotN_rot1 a v j (by omega)])]
    rw [cnt_rot1 m (fun H => P (rotN j H))]
    exact cnt_rotN (m + 1) j P (by omega)

theorem chosen_rotN (j : Nat) (G : List Bool) : chosen (rotN j G) = chosen G := by
  unfold rotN
  conv => rhs; rw [← List.take_append_drop j G]
  rw [chosen_append, chosen_append]; omega

theorem rot_rotN (j : Nat) (G : List Bool) : Rot G (rotN j G) :=
  ⟨G.take j, G.drop j, (List.take_append_drop j G).symm, rfl⟩

theorem mid_rotN (t j : Nat) (G : List Bool) : Mid t (rotN j G) ↔ Mid t G := by
  unfold Mid
  rw [chosen_rotN]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (pairs_rot (rot_rotN j G) h)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (pairs_rot (rot_symm (rot_rotN j G)) h)⟩

theorem head_rotN (j : Nat) (G : List Bool) (h : j < G.length) :
    (rotN j G).head? = (G.drop j).head? := by
  unfold rotN
  cases e : G.drop j with
  | nil =>
    have := congrArg List.length e
    simp at this; omega
  | cons x r => simp

/-- Summing over the positions counts the unmarked entries. -/
theorem count_unmarked : ∀ G : List Bool,
    sumBelow (fun j => ind ((G.drop j).head? = some false)) G.length = G.length - chosen G
  | [] => rfl
  | a :: v => by
    rw [List.length_cons, sumBelow_succ_left]
    simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons]
    rw [count_unmarked v]
    have := chosen_le v
    cases a
    · rw [ind_of rfl, chosen_false]; omega
    · rw [ind_of_not (by simp), chosen_true]; omega

/-! ## 3. Counting pairs (list, unmarked position) two ways -/

/-- The Mid lists whose first entry is unmarked. -/
noncomputable def midFirstF (n t : Nat) : Nat :=
  cnt (fun G => Mid t G ∧ G.head? = some false) (allWords n)

theorem mid_double (n t : Nat) :
    (n - (t + 2)) * countMid n t = n * midFirstF n t := by
  have h1 : sumBelow (fun j => cnt (fun G => Mid t G ∧ (rotN j G).head? = some false)
      (allWords n)) n = (n - (t + 2)) * countMid n t := by
    apply sum_cnt
    intro G hG
    have hl := len_of_mem hG
    by_cases hm : Mid t G
    · rw [ind_of hm, Nat.mul_one]
      rw [sumBelow_congr _ (fun j => ind ((G.drop j).head? = some false)) n
        (fun j hj => by
          dsimp only
          rw [head_rotN j G (by omega)]
          exact congrArg ind (propext ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩))]
      rw [← hl, count_unmarked, hm.1]
    · rw [ind_of_not hm, Nat.mul_zero]
      rw [sumBelow_congr _ (fun _ => 0) n (fun j _ => ind_of_not (fun h => hm h.1))]
      rw [sumBelow_const, Nat.mul_zero]
  have h2 : sumBelow (fun j => cnt (fun G => Mid t G ∧ (rotN j G).head? = some false)
      (allWords n)) n = n * midFirstF n t := by
    rw [sumBelow_congr _ (fun _ => midFirstF n t) n
      (fun j hj => by
        dsimp only
        rw [cnt_congr _ (fun G => Mid t (rotN j G) ∧ (rotN j G).head? = some false) _
          (fun G _ => by dsimp only; rw [mid_rotN])]
        exact cnt_rotN n j (fun H => Mid t H ∧ H.head? = some false) (by omega))]
    exact sumBelow_const _ n
  rw [← h1, h2]

/-! ## 4. Two pairs on the line -/

/-- An adjacent marked pair inside the list. -/
def HasTT (L : List Bool) : Prop := ∃ A B : List Bool, L = A ++ true :: true :: B

/-- Two adjacent marked pairs inside the list, on four distinct positions. -/
def LinTwo (L : List Bool) : Prop :=
  ∃ A B C : List Bool, L = A ++ true :: true :: (B ++ true :: true :: C)

theorem hasTT_cons (a : Bool) (v : List Bool) :
    HasTT (a :: v) ↔ (a = true ∧ ∃ B, v = true :: B) ∨ HasTT v := by
  constructor
  · rintro ⟨A, B, h⟩
    cases A with
    | nil => simp at h; exact Or.inl ⟨h.1, B, h.2⟩
    | cons c A => simp at h; exact Or.inr ⟨A, B, h.2⟩
  · rintro (⟨rfl, B, rfl⟩ | ⟨A, B, h⟩)
    · exact ⟨[], B, rfl⟩
    · exact ⟨a :: A, B, by rw [h]; rfl⟩

theorem linTwo_cons (a : Bool) (v : List Bool) :
    LinTwo (a :: v) ↔ (a = true ∧ ∃ B, v = true :: B ∧ HasTT B) ∨ LinTwo v := by
  constructor
  · rintro ⟨A, B, C, h⟩
    cases A with
    | nil => simp at h; exact Or.inl ⟨h.1, _, h.2, B, C, rfl⟩
    | cons c A => simp at h; exact Or.inr ⟨A, B, C, h.2⟩
  · rintro (⟨rfl, B, rfl, X, Y, rfl⟩ | ⟨A, B, C, h⟩)
    · exact ⟨[], X, Y, rfl⟩
    · exact ⟨a :: A, B, C, by rw [h]; rfl⟩

theorem hasTT_nil : ¬ HasTT [] := by rintro ⟨A, B, h⟩; cases A <;> simp at h
theorem linTwo_nil : ¬ LinTwo [] := by rintro ⟨A, B, C, h⟩; cases A <;> simp at h

/-- Cut at an unmarked entry, the circle is a line. -/
theorem pairs_false (X : List Bool) : TwoPairs (false :: X) ↔ LinTwo X := by
  constructor
  · rintro ⟨M, ⟨U, V, hL, rfl⟩, R1, R2, hM⟩
    cases U with
    | nil =>
      simp at hL; subst hL; simp at hM
    | cons u U =>
      simp at hL
      obtain ⟨rfl, rfl⟩ := hL
      rcases V with _ | ⟨x, _ | ⟨y, V⟩⟩
      · simp at hM
      · simp at hM
      · simp at hM
        obtain ⟨rfl, rfl, hV⟩ := hM
        rcases List.append_eq_append_iff.mp hV with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
        · cases a' with
          | nil => simp at h2
          | cons z a' =>
            simp at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨a', R2, V, by simp⟩
        · rcases c' with _ | ⟨z, _ | ⟨w, c'⟩⟩
          · simp at h2
          · simp at h2
          · simp at h2
            obtain ⟨rfl, rfl, rfl⟩ := h2
            exact ⟨U, R1, c', by simp [h1]⟩
  · rintro ⟨A, B, C, rfl⟩
    exact ⟨_, ⟨false :: A, true :: true :: (B ++ true :: true :: C), by simp, rfl⟩,
      B, C ++ false :: A, by simp⟩

/-! ## 5. Reading the line with a budget -/

/-- No adjacent marked pair: state 0 is free, state 1 has just read a mark. -/
def Iso : Nat → List Bool → Prop
  | _, [] => True
  | _, false :: v => Iso 0 v
  | 0, true :: v => Iso 1 v
  | _ + 1, true :: _ => False

/-- One run of two or three marks allowed: state 0 is free, state 1 has just read a single mark;
once the run is made the reading continues with `Iso 0`. -/
def Bud : Nat → List Bool → Prop
  | _, [] => True
  | 0, false :: v => Bud 0 v
  | 0, true :: v => Bud 1 v
  | _ + 1, false :: v => Bud 0 v
  | _ + 1, true :: v => Iso 0 v

theorem iso_nil (s : Nat) : Iso s [] = True := by cases s <;> rfl
theorem iso_false (s : Nat) (v : List Bool) : Iso s (false :: v) = Iso 0 v := by cases s <;> rfl
theorem bud_nil (s : Nat) : Bud s [] = True := by cases s <;> rfl

theorem iso_iff : ∀ v : List Bool, (Iso 0 v ↔ ¬ HasTT v) ∧ (Iso 1 v ↔ ¬ HasTT (true :: v))
  | [] => by
    refine ⟨?_, ?_⟩
    · rw [iso_nil]; simp [hasTT_nil]
    · rw [iso_nil]; simp [hasTT_cons, hasTT_nil]
  | false :: w => by
    have ih := iso_iff w
    refine ⟨?_, ?_⟩
    · rw [iso_false, hasTT_cons]; simp; exact ih.1
    · rw [iso_false, hasTT_cons, hasTT_cons]; simp; exact ih.1
  | true :: w => by
    have ih := iso_iff w
    refine ⟨?_, ?_⟩
    · exact ih.2
    · show False ↔ _; simp; exact ⟨[], w, rfl⟩

theorem bud_iff : ∀ v : List Bool, (Bud 0 v ↔ ¬ LinTwo v) ∧ (Bud 1 v ↔ ¬ LinTwo (true :: v))
  | [] => by
    refine ⟨?_, ?_⟩
    · rw [bud_nil]; simp [linTwo_nil]
    · rw [bud_nil]; simp [linTwo_cons, linTwo_nil, hasTT_nil]
  | false :: w => by
    have ih := bud_iff w
    refine ⟨?_, ?_⟩
    · show Bud 0 w ↔ _; rw [linTwo_cons]; simp; exact ih.1
    · show Bud 0 w ↔ _; rw [linTwo_cons, linTwo_cons]; simp; exact ih.1
  | true :: w => by
    have ih := bud_iff w
    refine ⟨?_, ?_⟩
    · exact ih.2
    · show Iso 0 w ↔ _
      rw [(iso_iff w).1, linTwo_cons, linTwo_cons]
      constructor
      · rintro h (⟨_, B, hB, hT⟩ | (⟨_, B, hB, hT⟩ | hL))
        · cases hB; exact h hT
        · subst hB; exact h ((hasTT_cons true B).mpr (Or.inr hT))
        · obtain ⟨A, B, C, hL⟩ := hL
          exact h ⟨A, B ++ true :: true :: C, hL⟩
      · intro h hT
        exact h (Or.inl ⟨rfl, w, rfl, hT⟩)

/-! ## 6. The line counts -/

noncomputable def isoCount (m k s : Nat) : Nat := cnt (fun v => Iso s v ∧ chosen v = k) (allWords m)
noncomputable def budCount (m k s : Nat) : Nat := cnt (fun v => Bud s v ∧ chosen v = k) (allWords m)

theorem count_base (P : Nat → List Bool → Prop) (hP : ∀ s, P s []) (k s : Nat) :
    cnt (fun v => P s v ∧ chosen v = k) (allWords 0) = if k = 0 then 1 else 0 := by
  show cnt _ [[]] = _
  rw [cnt_cons, cnt_nil]
  cases k with
  | zero => rw [ind_of ⟨hP s, rfl⟩]; rfl
  | succ j => rw [ind_of_not (by rintro ⟨_, h⟩; simp [chosen] at h)]; rfl

/-- Splitting by the first entry, no marks. -/
theorem count_step_zero (P Pf : List Bool → Prop) (hf : ∀ v, P (false :: v) ↔ Pf v) (m : Nat) :
    cnt (fun v => P v ∧ chosen v = 0) (allWords (m + 1)) =
      cnt (fun v => Pf v ∧ chosen v = 0) (allWords m) := by
  rw [cnt_succ]
  rw [cnt_congr (fun v => P (false :: v) ∧ chosen (false :: v) = 0)
    (fun v => Pf v ∧ chosen v = 0) _ (fun v _ => by dsimp only; rw [hf, chosen_false])]
  rw [cnt_congr (fun v => P (true :: v) ∧ chosen (true :: v) = 0) (fun _ => False) _
    (fun v _ => by dsimp only; rw [chosen_true]; simp), cnt_false, Nat.add_zero]

/-- Splitting by the first entry, j + 1 marks. -/
theorem count_step_succ (P Pf Pt : List Bool → Prop) (hf : ∀ v, P (false :: v) ↔ Pf v)
    (ht : ∀ v, P (true :: v) ↔ Pt v) (m j : Nat) :
    cnt (fun v => P v ∧ chosen v = j + 1) (allWords (m + 1)) =
      cnt (fun v => Pf v ∧ chosen v = j + 1) (allWords m) +
        cnt (fun v => Pt v ∧ chosen v = j) (allWords m) := by
  rw [cnt_succ]
  rw [cnt_congr (fun v => P (false :: v) ∧ chosen (false :: v) = j + 1)
    (fun v => Pf v ∧ chosen v = j + 1) _ (fun v _ => by dsimp only; rw [hf, chosen_false])]
  rw [cnt_congr (fun v => P (true :: v) ∧ chosen (true :: v) = j + 1)
    (fun v => Pt v ∧ chosen v = j) _
    (fun v _ => by
      dsimp only
      rw [ht, chosen_true]
      constructor <;> intro h <;> exact ⟨h.1, by omega⟩)]

theorem cnt_false_and (j : Nat) (L : List (List Bool)) :
    cnt (fun v => False ∧ chosen v = j) L = 0 := by
  rw [cnt_congr _ (fun _ => False) _ (fun v _ => by simp), cnt_false]

theorem iso0_zero (m : Nat) : isoCount (m + 1) 0 0 = isoCount m 0 0 :=
  count_step_zero (Iso 0) (Iso 0) (fun v => by rw [iso_false]) m
theorem iso0_succ (m j : Nat) : isoCount (m + 1) (j + 1) 0 = isoCount m (j + 1) 0 + isoCount m j 1 :=
  count_step_succ (Iso 0) (Iso 0) (Iso 1) (fun v => by rw [iso_false]) (fun _ => Iff.rfl) m j
theorem iso1_zero (m : Nat) : isoCount (m + 1) 0 1 = isoCount m 0 0 :=
  count_step_zero (Iso 1) (Iso 0) (fun v => by rw [iso_false]) m
theorem iso1_succ (m j : Nat) : isoCount (m + 1) (j + 1) 1 = isoCount m (j + 1) 0 := by
  unfold isoCount
  rw [count_step_succ (Iso 1) (Iso 0) (fun _ => False) (fun v => by rw [iso_false])
    (fun _ => Iff.rfl) m j, cnt_false_and, Nat.add_zero]

theorem isoCount_eq : ∀ m k : Nat,
    isoCount m k 0 = choose (m + 1 - k) k ∧ isoCount m k 1 = choose (m - k) k
  | 0, k => by
    unfold isoCount
    rw [count_base Iso (fun s => by rw [iso_nil]; trivial) k 0,
      count_base Iso (fun s => by rw [iso_nil]; trivial) k 1]
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      exact ⟨by rw [show 0 + 1 - (j + 1) = 0 by omega]; rfl, by rw [show 0 - (j + 1) = 0 by omega]; rfl⟩
  | m + 1, k => by
    have ih := isoCount_eq m
    cases k with
    | zero =>
      rw [iso0_zero, iso1_zero, (ih 0).1, choose_zero, choose_zero]
      exact ⟨rfl, rfl⟩
    | succ j =>
      rw [iso0_succ, iso1_succ, (ih (j + 1)).1, (ih j).2]
      refine ⟨?_, by first | rfl | (congr 1; omega)⟩
      by_cases h : j ≤ m
      · rw [show m + 1 - (j + 1) = m - j by omega, show m + 1 + 1 - (j + 1) = (m - j) + 1 by omega,
          choose_succ_succ]
        omega
      · rw [show m + 1 - (j + 1) = 0 by omega, show m + 1 + 1 - (j + 1) = 0 by omega,
          show m - j = 0 by omega, choose_lt 0 j (by omega), Nat.add_zero]

theorem bud0_zero (m : Nat) : budCount (m + 1) 0 0 = budCount m 0 0 :=
  count_step_zero (Bud 0) (Bud 0) (fun _ => Iff.rfl) m
theorem bud0_succ (m j : Nat) : budCount (m + 1) (j + 1) 0 = budCount m (j + 1) 0 + budCount m j 1 :=
  count_step_succ (Bud 0) (Bud 0) (Bud 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl) m j
theorem bud1_zero (m : Nat) : budCount (m + 1) 0 1 = budCount m 0 0 :=
  count_step_zero (Bud 1) (Bud 0) (fun _ => Iff.rfl) m
theorem bud1_succ (m j : Nat) : budCount (m + 1) (j + 1) 1 = budCount m (j + 1) 0 + isoCount m j 0 :=
  count_step_succ (Bud 1) (Bud 0) (Iso 0) (fun _ => Iff.rfl) (fun _ => Iff.rfl) m j

/-- The extra term of the budget count: f · C(f, j) when k = j + 2 and f = m − j − 1. -/
def extra (m : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | j + 2 => (m - j - 1) * choose (m - j - 1) j

theorem budCount_base (k s : Nat) : budCount 0 k s = if k = 0 then 1 else 0 :=
  count_base Bud (fun s => by rw [bud_nil]; trivial) k s

/-- **The line count with a budget.** -/
theorem budCount_eq : ∀ m k : Nat, budCount m k 0 = choose (m + 1 - k) k + extra m k
  | 0, 0 => by rw [budCount_base]; rfl
  | 0, 1 => by rw [budCount_base]; rfl
  | 0, j + 2 => by
    rw [budCount_base]
    show _ = choose (0 + 1 - (j + 2)) (j + 2) + (0 - j - 1) * choose (0 - j - 1) j
    rw [show 0 + 1 - (j + 2) = 0 by omega, show 0 - j - 1 = 0 by omega, Nat.zero_mul,
      choose_lt 0 (j + 2) (by omega)]
    simp
  | 1, 0 => by rw [bud0_zero, budCount_base]; rfl
  | 1, 1 => by rw [bud0_succ, budCount_base, budCount_base]; rfl
  | 1, j + 2 => by
    rw [bud0_succ, budCount_base, budCount_base]
    show _ = choose (1 + 1 - (j + 2)) (j + 2) + (1 - j - 1) * choose (1 - j - 1) j
    rw [show 1 + 1 - (j + 2) = 0 by omega, show 1 - j - 1 = 0 by omega, Nat.zero_mul,
      choose_lt 0 (j + 2) (by omega)]
    simp
  | m + 2, 0 => by
    rw [bud0_zero, budCount_eq (m + 1) 0, choose_zero, choose_zero]
    rfl
  | m + 2, 1 => by
    rw [bud0_succ, bud1_zero, budCount_eq (m + 1) 1, budCount_eq m 0]
    show choose (m + 1 + 1 - 1) 1 + 0 + (choose (m + 1 - 0) 0 + 0) = choose (m + 2 + 1 - 1) 1 + 0
    have hc : choose (m + 1 + 1) 1 = choose (m + 1) 0 + choose (m + 1) 1 := choose_succ_succ _ _
    rw [show m + 2 + 1 - 1 = (m + 1) + 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      show m + 1 - 0 = m + 1 by omega, hc, choose_zero]
    omega
  | m + 2, i + 2 => by
    rw [bud0_succ, bud1_succ, budCount_eq (m + 1) (i + 2), budCount_eq m (i + 1), (isoCount_eq m i).1]
    show choose (m + 1 + 1 - (i + 2)) (i + 2) + (m + 1 - i - 1) * choose (m + 1 - i - 1) i +
        (choose (m + 1 - (i + 1)) (i + 1) + extra m (i + 1) + choose (m + 1 - i) i) =
      choose (m + 2 + 1 - (i + 2)) (i + 2) + (m + 2 - i - 1) * choose (m + 2 - i - 1) i
    by_cases h : i ≤ m
    · obtain ⟨y, rfl⟩ : ∃ y, m = y + i := ⟨m - i, by omega⟩
      rw [show y + i + 1 + 1 - (i + 2) = y by omega, show y + i + 1 - i - 1 = y by omega,
        show y + i + 1 - (i + 1) = y by omega, show y + i + 2 + 1 - (i + 2) = y + 1 by omega,
        show y + i + 2 - i - 1 = y + 1 by omega, show y + i + 1 - i = y + 1 by omega,
        choose_succ_succ y (i + 1), Nat.succ_mul]
      cases i with
      | zero =>
        show choose y 2 + y * choose y 0 + (choose y 1 + 0 + choose (y + 1) 0) =
          choose y 1 + choose y 2 + (y * choose (y + 1) 0 + choose (y + 1) 0)
        rw [choose_zero, choose_zero]
        omega
      | succ i' =>
        show choose y (i' + 3) + y * choose y (i' + 1) +
            (choose y (i' + 2) + (y + i' + 1 - i' - 1) * choose (y + i' + 1 - i' - 1) i' +
              choose (y + 1) (i' + 1)) =
          choose y (i' + 2) + choose y (i' + 3) +
            (y * choose (y + 1) (i' + 1) + choose (y + 1) (i' + 1))
        rw [show y + i' + 1 - i' - 1 = y by omega, choose_succ_succ y i', Nat.mul_add]
        omega
    · have e : extra m (i + 1) = 0 := by
        cases i with
        | zero => rfl
        | succ i' => show (m - i' - 1) * _ = 0; rw [show m - i' - 1 = 0 by omega, Nat.zero_mul]
      rw [e, show m + 1 + 1 - (i + 2) = 0 by omega, show m + 1 - i - 1 = 0 by omega,
        show m + 1 - (i + 1) = 0 by omega, show m + 2 + 1 - (i + 2) = 0 by omega,
        show m + 2 - i - 1 = 0 by omega, show m + 1 - i = 0 by omega, Nat.zero_mul,
        choose_lt 0 (i + 2) (by omega), choose_lt 0 (i + 1) (by omega), choose_lt 0 i (by omega)]

/-! ## 7. The Mid lists that start unmarked -/

theorem midFirstF_eq (m t : Nat) : midFirstF (m + 1) t = budCount m (t + 2) 0 := by
  unfold midFirstF budCount
  rw [cnt_succ]
  rw [cnt_congr (fun v => Mid t (true :: v) ∧ (true :: v).head? = some false) (fun _ => False) _
    (fun v _ => by simp), cnt_false, Nat.add_zero]
  apply cnt_congr
  intro v _
  dsimp only
  unfold Mid
  rw [chosen_false, pairs_false, (bud_iff v).1]
  simp only [List.head?_cons, and_true]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-! ## 8. Binomial facts -/

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    have e : choose (n + 1) 1 = choose n 0 + choose n 1 := choose_succ_succ n 0
    rw [e, choose_zero, choose_one n]; omega

/-- Absorption: (c + 1) · C(g + 1, c + 1) = (g + 1) · C(g, c). -/
theorem absorb : ∀ g c : Nat, (c + 1) * choose (g + 1) (c + 1) = (g + 1) * choose g c
  | g, 0 => by
    rw [choose_one, choose_zero]; omega
  | 0, c + 1 => by
    rw [choose_succ_succ, choose_zero_succ, choose_zero_succ]
    simp
  | g + 1, c + 1 => by
    have h1 := absorb g c
    have h2 := absorb g (c + 1)
    have e1 : choose (g + 1 + 1) (c + 1 + 1) = choose (g + 1) (c + 1) + choose (g + 1) (c + 1 + 1) :=
      choose_succ_succ _ _
    have e2 : choose (g + 1) (c + 1) = choose g c + choose g (c + 1) := choose_succ_succ _ _
    rw [e1, Nat.mul_add, h2, Nat.succ_mul (c + 1) (choose (g + 1) (c + 1)), h1,
      Nat.succ_mul (g + 1) (choose (g + 1) (c + 1))]
    rw [show (g + 1) * choose (g + 1) (c + 1) = (g + 1) * choose g c + (g + 1) * choose g (c + 1) by
      rw [e2, Nat.mul_add]]
    omega

/-! ## 9. The Middle branch -/

/-- The all-marked list is TwoPairs once it has at least four entries. -/
theorem pairs_all (k : Nat) : TwoPairs (List.replicate (k + 4) true) :=
  ⟨_, rot_refl _, [], List.replicate k true, by simp [List.replicate_succ]⟩

theorem all_marked : ∀ G : List Bool, chosen G = G.length → G = List.replicate G.length true
  | [] => fun _ => rfl
  | a :: v => fun h => by
    have := chosen_le v
    cases a
    · rw [chosen_false] at h; simp at h; omega
    · rw [chosen_true] at h
      have h' : chosen v = v.length := by simp at h; omega
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons true) (all_marked v h')

/-- No Mid list has at most t + 2 entries. -/
theorem mid_short (n t : Nat) (ht : 2 ≤ t) (hn : n ≤ t + 2) : countMid n t = 0 := by
  unfold countMid
  rw [cnt_congr (Mid t) (fun _ => False) _ (fun G hG => ⟨fun h => ?_, False.elim⟩)]
  · exact cnt_false _
  · have hl := len_of_mem hG
    have hc := chosen_le G
    obtain ⟨h1, h2⟩ := h
    have e : chosen G = G.length := by omega
    have hG' := all_marked G e
    apply h2
    rw [hG', show G.length = (t - 2) + 4 by omega]
    exact pairs_all (t - 2)

/-- The formula with b = t + 2, as a computable function. -/
def midFormula (n t : Nat) : Nat :=
  choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 2 - 1) + n * choose (n - (t + 2)) t

/-- **The Middle branch.** For n ≥ 1 and t ≥ 2, with b = t + 2,
countMid n t = C(n − b, b) + C(n − b − 1, b − 1) + n · C(n − b, t). -/
theorem mid_count (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countMid n t = choose (n - (t + 2)) (t + 2) + choose (n - (t + 2) - 1) (t + 2 - 1) +
      n * choose (n - (t + 2)) t := by
  by_cases hs : n ≤ t + 2
  · rw [mid_short n t ht hs, show n - (t + 2) = 0 by omega, show 0 - 1 = 0 from rfl,
      choose_lt 0 (t + 2) (by omega), choose_lt 0 (t + 2 - 1) (by omega), choose_lt 0 t (by omega),
      Nat.mul_zero]
  · obtain ⟨g, hg⟩ : ∃ g, n = g + 1 + (t + 2) := ⟨n - (t + 3), by omega⟩
    subst hg
    have hd := mid_double (g + 1 + (t + 2)) t
    have hE : midFirstF (g + 1 + (t + 2)) t = choose (g + 1) (t + 2) + (g + 1) * choose (g + 1) t := by
      rw [show g + 1 + (t + 2) = (g + t + 2) + 1 by omega, midFirstF_eq, budCount_eq]
      show choose (g + t + 2 + 1 - (t + 2)) (t + 2) +
          (g + t + 2 - t - 1) * choose (g + t + 2 - t - 1) t = _
      rw [show g + t + 2 + 1 - (t + 2) = g + 1 by omega, show g + t + 2 - t - 1 = g + 1 by omega]
    rw [hE, show g + 1 + (t + 2) - (t + 2) = g + 1 by omega] at hd
    rw [show g + 1 + (t + 2) - (t + 2) = g + 1 by omega, show g + 1 - 1 = g by omega,
      show t + 2 - 1 = t + 1 by omega]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g + 1 by omega)
    rw [hd]
    have ha : (t + 2) * choose (g + 1) (t + 2) = (g + 1) * choose g (t + 1) := absorb g (t + 1)
    generalize choose (g + 1) (t + 2) = X at ha ⊢
    generalize choose g (t + 1) = Y at ha ⊢
    generalize choose (g + 1) t = Z
    generalize g + 1 = a at ha ⊢
    generalize t + 2 = c at ha ⊢
    rw [Nat.mul_add (a + c) X (a * Z), Nat.add_mul a c X, ha, Nat.mul_left_comm (a + c) a Z,
      Nat.mul_add a (X + Y) ((a + c) * Z), Nat.mul_add a X Y]

/-- The same, written with b as a separate name. -/
theorem mid_count_b (n t b : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) (hb : b = t + 2) :
    countMid n t = choose (n - b) b + choose (n - b - 1) (b - 1) + n * choose (n - b) t := by
  subst hb; exact mid_count n t hn ht

/-- **Empty range.** For t ≥ 2 and n < 2t + 2 (n = 0 included) there is no Mid list, and the
formula is 0. -/
theorem mid_empty (n t : Nat) (ht : 2 ≤ t) (h : n < 2 * t + 2) :
    countMid n t = 0 ∧ midFormula n t = 0 := by
  have hf : midFormula n t = 0 := by
    unfold midFormula
    rw [choose_lt (n - (t + 2)) (t + 2) (by omega), choose_lt (n - (t + 2) - 1) (t + 2 - 1) (by omega),
      choose_lt (n - (t + 2)) t (by omega), Nat.mul_zero]
  refine ⟨?_, hf⟩
  cases n with
  | zero => exact mid_short 0 t ht (by omega)
  | succ k => rw [mid_count (k + 1) t (by omega) ht]; exact hf

/-- **First nonempty case.** For t ≥ 2 and n = 2t + 2 there are exactly 2t + 2 Mid lists; the
formula gives 0 + 0 + (2t + 2) · C(t, t). -/
theorem mid_first (t : Nat) (ht : 2 ≤ t) :
    countMid (2 * t + 2) t = 2 * t + 2 ∧ choose (2 * t + 2 - (t + 2)) (t + 2) = 0 ∧
      choose (2 * t + 2 - (t + 2) - 1) (t + 2 - 1) = 0 ∧ choose (2 * t + 2 - (t + 2)) t = 1 := by
  have h1 : choose (2 * t + 2 - (t + 2)) (t + 2) = 0 := choose_lt _ _ (by omega)
  have h2 : choose (2 * t + 2 - (t + 2) - 1) (t + 2 - 1) = 0 := choose_lt _ _ (by omega)
  have h3 : choose (2 * t + 2 - (t + 2)) t = 1 := by
    rw [show 2 * t + 2 - (t + 2) = t by omega, choose_self]
  refine ⟨?_, h1, h2, h3⟩
  rw [mid_count (2 * t + 2) t (by omega) ht, h1, h2, h3]
  omega

/-! ## 10. Examples (by `decide`) -/

example : midFormula 8 2 = 50 := by decide
example : midFormula 10 2 = 175 := by decide
example : midFormula 12 3 = 456 := by decide
example : midFormula 14 4 = 1029 := by decide
example : midFormula 15 5 = 855 := by decide
example : midFormula 11 5 = 0 := by decide
example : midFormula 12 5 = 12 := by decide

end QuillMid

#print axioms QuillMid.sum_cnt
#print axioms QuillMid.cnt_rot1
#print axioms QuillMid.cnt_rotN
#print axioms QuillMid.mid_rotN
#print axioms QuillMid.count_unmarked
#print axioms QuillMid.mid_double
#print axioms QuillMid.pairs_false
#print axioms QuillMid.iso_iff
#print axioms QuillMid.bud_iff
#print axioms QuillMid.isoCount_eq
#print axioms QuillMid.budCount_eq
#print axioms QuillMid.midFirstF_eq
#print axioms QuillMid.absorb
#print axioms QuillMid.mid_short
#print axioms QuillMid.mid_count
#print axioms QuillMid.mid_count_b
#print axioms QuillMid.mid_empty
#print axioms QuillMid.mid_first
