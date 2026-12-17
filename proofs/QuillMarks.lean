/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Parity and realizability of marked gaps.
-/
import QuillGaps
open PaperII QuillCircle

namespace QuillMarks

/-! ## 1. The closing mark, computed -/

/-- The closing gap is marked exactly when the number of ordinary marks has the wrong parity. -/
theorem marks_closed (p a : Bool) (r : Word) :
    marks p (a :: r) = gaps (a :: r) ++ [odd (chosen (gaps (a :: r))) != p] := by
  show gaps (a :: r) ++ [closing p (a :: r)] = _
  congr 2
  simp only [closing]
  rw [last_parity a r, bne_cancel, chosen_gaps]

/-! ## 2. Building a word from its ordinary gaps -/

/-- The signs after the first sign `a`, each one changed where the gap is marked. -/
def follow : Bool → List Bool → Word
  | _, [] => []
  | a, g :: gs => (a != g) :: follow (a != g) gs

theorem gaps_follow : ∀ (a : Bool) (gs : List Bool), gaps (a :: follow a gs) = gs
  | _, [] => rfl
  | a, g :: gs => by
    show (a != (a != g)) :: gaps ((a != g) :: follow (a != g) gs) = g :: gs
    rw [gaps_follow (a != g) gs]
    cases a <;> cases g <;> rfl

/-! ## 3. A word is fixed by its first sign and its gaps -/

theorem gaps_inj : ∀ (a : Bool) (r r' : Word), gaps (a :: r) = gaps (a :: r') → r = r'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp [gaps] at h
  | _, _ :: _, [], h => by simp [gaps] at h
  | a, b :: r, b' :: r', h => by
    simp only [gaps, List.cons.injEq] at h
    have hb : b = b' := by cases a <;> cases b <;> cases b' <;> simp_all
    subst hb
    rw [gaps_inj b r r' h.2]

theorem empty_marks (p : Bool) (w : Word) : marks p w = [] ↔ w = [] := by
  cases w with
  | nil => simp [marks]
  | cons a r => simp [marks]

/-- Two words with the same marks and the same first sign are equal. -/
theorem unique_head (p : Bool) (w₁ w₂ : Word) (h : marks p w₁ = marks p w₂)
    (hh : w₁.head? = w₂.head?) : w₁ = w₂ := by
  cases w₁ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b r => simp at hh
  | cons a r =>
    cases w₂ with
    | nil => simp at hh
    | cons b r' =>
      simp at hh
      subst hh
      have hl : (gaps (a :: r)).length = (gaps (a :: r')).length := by
        have := congrArg List.length h
        simp only [marks, List.length_append, List.length_singleton] at this
        omega
      have hg : gaps (a :: r) = gaps (a :: r') := (List.append_inj h hl).1
      rw [gaps_inj a r r' hg]

/-! ## 4. Complements have the same marks -/

theorem gaps_not : ∀ w : Word, gaps (w.map not) = gaps w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    have ih := gaps_not (b :: w)
    simp only [List.map_cons] at ih ⊢
    simp only [gaps]
    rw [ih]
    cases a <;> cases b <;> rfl

theorem last_not : ∀ (r : Word) (a : Bool), (r.map not).getLastD (!a) = !(r.getLastD a)
  | [], _ => rfl
  | b :: r, a => by
    simp only [List.map_cons, List.getLastD_cons]
    exact last_not r b

theorem marks_not (p : Bool) (w : Word) : marks p (w.map not) = marks p w := by
  cases w with
  | nil => rfl
  | cons a r =>
    show gaps ((a :: r).map not) ++ [closing p ((a :: r).map not)] = gaps (a :: r) ++ [closing p (a :: r)]
    rw [gaps_not]
    congr 2
    simp only [List.map_cons, closing]
    rw [last_not r a]
    cases r.getLastD a <;> cases a <;> cases p <;> rfl

/-! ## 5. The parity criterion -/

/-- **Existence for a chosen first sign.** -/
theorem exists_head (t : Nat) (G : List Bool) (hG : G ≠ []) (hp : chosen G % 2 = t % 2) (a : Bool) :
    ∃ w : Word, w.head? = some a ∧ marks (odd t) w = G := by
  rcases snoc_cases G with h | ⟨I, g, rfl⟩
  · exact absurd h hG
  · refine ⟨a :: follow a I, rfl, ?_⟩
    rw [marks_closed, gaps_follow]
    congr 2
    rw [chosen_append] at hp
    have h2 := Nat.mod_two_eq_zero_or_one (chosen I)
    have h3 := Nat.mod_two_eq_zero_or_one t
    cases g <;> simp [chosen] at hp <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [odd, h2, h3] <;> omega

/-- **The parity criterion.** A nonempty labelled gap list is the list of marks of some word for
the target `t` exactly when its number of marks has the parity of `t`. -/
theorem realizable_iff (t : Nat) (G : List Bool) (hG : G ≠ []) :
    (∃ w : Word, marks (odd t) w = G) ↔ chosen G % 2 = t % 2 := by
  constructor
  · rintro ⟨w, rfl⟩
    cases w with
    | nil => exact absurd rfl hG
    | cons a r => exact marks_parity a r t
  · intro hp
    obtain ⟨w, _, hw⟩ := exists_head t G hG hp true
    exact ⟨w, hw⟩

/-- **Exactly one word per first sign.** -/
theorem exactly_one (t : Nat) (G : List Bool) (hG : G ≠ []) (hp : chosen G % 2 = t % 2) (a : Bool) :
    ∃ w : Word, (w.head? = some a ∧ marks (odd t) w = G) ∧
      ∀ v : Word, v.head? = some a → marks (odd t) v = G → v = w := by
  obtain ⟨w, hh, hw⟩ := exists_head t G hG hp a
  refine ⟨w, ⟨hh, hw⟩, fun v hv hvm => unique_head (odd t) v w (by rw [hvm, hw]) (by rw [hv, hh])⟩

/-- **The two words are complements.** Two words with the same nonempty marks and different first
signs are complements of each other. -/
theorem complement (p : Bool) (w₁ w₂ : Word) (h : marks p w₁ = marks p w₂) (hne : marks p w₁ ≠ [])
    (hh : w₁.head? ≠ w₂.head?) : w₂ = w₁.map not := by
  cases w₁ with
  | nil => exact absurd rfl hne
  | cons a r =>
    cases w₂ with
    | nil => exact absurd ((empty_marks p []).mpr rfl) (by rw [← h]; exact hne)
    | cons b r' =>
      have hb : b = !a := by
        simp at hh
        cases a <;> cases b <;> simp_all
      apply unique_head p
      · rw [marks_not, h]
      · simp [hb]

/-- **Exactly two words, complements of each other.** -/
theorem exactly_two (t : Nat) (G : List Bool) (hG : G ≠ []) (hp : chosen G % 2 = t % 2) :
    ∃ w : Word, marks (odd t) w = G ∧ marks (odd t) (w.map not) = G ∧ w ≠ w.map not ∧
      ∀ v : Word, marks (odd t) v = G → v = w ∨ v = w.map not := by
  obtain ⟨w, hh, hw⟩ := exists_head t G hG hp true
  refine ⟨w, hw, by rw [marks_not, hw], ?_, ?_⟩
  · intro e
    cases w with
    | nil => simp at hh
    | cons a r => simp at e
  · intro v hv
    by_cases e : v.head? = w.head?
    · exact Or.inl (unique_head (odd t) v w (by rw [hv, hw]) e)
    · exact Or.inr (complement (odd t) w v (by rw [hv, hw]) (by rw [hw]; exact hG) (fun e' => e e'.symm))

/-! ## 6. Examples -/

-- Target 2, gap list F T F T: two marks, even. The two words are A A B B and B B A A.
example : marks (odd 2) [true, true, false, false] = [false, true, false, true] := by decide
example : marks (odd 2) [false, false, true, true] = [false, true, false, true] := by decide
-- Target 3, the same gap list: count 2, odd target, so no word gives it.
example : ¬ ∃ w : Word, marks (odd 3) w = [false, true, false, true] := by
  rw [realizable_iff 3 _ (by simp)]
  decide
-- Target 3, gap list F T T T: three marks. Words A A B A and B B A B.
example : marks (odd 3) [true, true, false, true] = [false, true, true, true] := by decide
-- The empty list: realized by the empty word alone, for every target, odd ones included,
-- although its count 0 does not have the parity of an odd target.
example : marks (odd 3) [] = [] := rfl
example : ¬ (chosen ([] : List Bool) % 2 = 3 % 2) := by decide

end QuillMarks

#print axioms QuillMarks.marks_closed
#print axioms QuillMarks.gaps_inj
#print axioms QuillMarks.unique_head
#print axioms QuillMarks.marks_not
#print axioms QuillMarks.empty_marks
#print axioms QuillMarks.exists_head
#print axioms QuillMarks.realizable_iff
#print axioms QuillMarks.exactly_one
#print axioms QuillMarks.complement
#print axioms QuillMarks.exactly_two
