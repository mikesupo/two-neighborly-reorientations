/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Closing the list of runs into a circle.
-/
import PaperII
import BlockingSets
open PaperII

namespace QuillCircle

/-! ## 1. Marked gaps of a word -/

/-- Number of entries that are `true`. -/
def chosen : List Bool → Nat
  | [] => 0
  | a :: A => (if a then 1 else 0) + chosen A

/-- Number of places inside the word where the sign changes. -/
def flips : Word → Nat
  | a :: b :: w => (if a = b then 0 else 1) + flips (b :: w)
  | _ => 0

/-- The marks on the ordinary gaps, in order: gap `g` is marked when signs `g` and `g + 1` differ. -/
def gaps : Word → List Bool
  | a :: b :: w => (a != b) :: gaps (b :: w)
  | _ => []

/-- The mark on the closing gap: the last sign differs from the first sign XOR `p`. -/
def closing (p : Bool) : Word → Bool
  | [] => false
  | a :: w => w.getLastD a != (a != p)

/-- All `n` marks of a word of length `n`: the ordinary gaps, then the closing gap. -/
def marks (p : Bool) : Word → List Bool
  | [] => []
  | a :: w => gaps (a :: w) ++ [closing p (a :: w)]

/-- The parity of a target, as the twist of the closing gap. -/
def odd (m : Nat) : Bool := decide (m % 2 = 1)

/-- Sign by sign XOR of two words. -/
def wxor (y f : Word) : Word := List.zipWith (· != ·) y f

theorem chosen_append (A B : List Bool) : chosen (A ++ B) = chosen A + chosen B := by
  induction A with
  | nil => simp [chosen]
  | cons a A ih => simp [chosen, ih]; omega

theorem chosen_gaps : ∀ w : Word, chosen (gaps w) = flips w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    have ih := chosen_gaps (b :: w)
    cases a <;> cases b <;> simp [gaps, flips, chosen, ih]

theorem gaps_length : ∀ w : Word, (gaps w).length = w.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    have ih := gaps_length (b :: w)
    simp [gaps, ih]

theorem seek_flips : ∀ (a : Bool) (w : Word), seek (!a) w = flips (a :: w)
  | _, [] => rfl
  | a, c :: w => by
    have h1 := seek_flips a w
    have h2 := seek_flips c w
    cases a <;> cases c <;> simp_all [seek, flips]

theorem runs_flips (a : Bool) (w : Word) : runs (a :: w) = 1 + flips (a :: w) := by
  simp [runs, seek_flips]

theorem bne_cancel (a x y : Bool) : ((a != x) != (a != y)) = (x != y) := by
  cases a <;> cases x <;> cases y <;> rfl

theorem odd_succ (k : Nat) : odd (1 + k) = !odd k := by
  have h := Nat.mod_two_eq_zero_or_one k
  rcases h with h | h <;> simp [odd, h] <;> omega

/-- The last sign is the first sign, inverted when the number of changes is odd. -/
theorem last_parity : ∀ (a : Bool) (w : Word), w.getLastD a = (a != odd (flips (a :: w)))
  | a, [] => by cases a <;> simp [flips, odd]
  | a, c :: w => by
    have ih := last_parity c w
    rw [List.getLastD_cons, ih]
    cases a <;> cases c <;> simp [flips, odd_succ]

/-- **N1.** The number of marks is the run count when that has the parity of `m`, and one less
otherwise. So it is the largest number of the parity of `m` that is not above the run count. -/
theorem marks_count (a : Bool) (w : Word) (m : Nat) :
    chosen (marks (odd m) (a :: w)) =
      if runs (a :: w) % 2 = m % 2 then runs (a :: w) else runs (a :: w) - 1 := by
  rw [runs_flips]
  simp only [marks, chosen_append, chosen_gaps, closing, last_parity a w, chosen]
  rw [bne_cancel]
  generalize flips (a :: w) = F
  have hF := Nat.mod_two_eq_zero_or_one F
  have hm := Nat.mod_two_eq_zero_or_one m
  have h1 : (1 + F) % 2 = (1 + F % 2) % 2 := by omega
  rcases hF with hF | hF <;> rcases hm with hm | hm <;> simp [odd, hF, hm, h1] <;> omega

/-- The marks have the parity of the target. -/
theorem marks_parity (a : Bool) (w : Word) (m : Nat) :
    chosen (marks (odd m) (a :: w)) % 2 = m % 2 := by
  rw [marks_count]
  have h : 1 ≤ runs (a :: w) := by rw [runs_flips]; omega
  split <;> omega

/-- **N1, as it is used.** A word has `m` runs exactly when it has `m` marks. -/
theorem enough_iff (w : Word) (m : Nat) : m ≤ runs w ↔ m ≤ chosen (marks (odd m) w) := by
  cases w with
  | nil => simp [runs, marks, chosen]
  | cons a w =>
    rw [marks_count]
    split <;> omega

/-! ## 2. Inverting a set of signs -/

theorem gaps_xor : ∀ (y f : Word), y.length = f.length → gaps (wxor y f) = wxor (gaps y) (gaps f)
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | a :: b :: y, c :: d :: f, h => by
    have ih := gaps_xor (b :: y) (d :: f) (by simpa using h)
    simp only [wxor, List.zipWith_cons_cons, gaps] at ih ⊢
    rw [ih]
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

theorem last_xor : ∀ (y f : Word) (a c : Bool), y.length = f.length →
    (wxor y f).getLastD (a != c) = (y.getLastD a != f.getLastD c)
  | [], [], _, _, _ => rfl
  | b :: y, d :: f, _, _, h => by
    simp only [wxor, List.zipWith_cons_cons, List.getLastD_cons]
    exact last_xor y f b d (by simpa using h)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- **N2.** Inverting the signs in `f` changes exactly the marks on the boundary of `f`, the closing
gap included. The boundary of `f` is its own set of marks with no twist. -/
theorem marks_xor (p : Bool) (y f : Word) (h : y.length = f.length) :
    marks p (wxor y f) = wxor (marks p y) (marks false f) := by
  cases y with
  | nil =>
    cases f with
    | nil => rfl
    | cons c f => simp at h
  | cons a y =>
    cases f with
    | nil => simp at h
    | cons c f =>
      have hl : y.length = f.length := by simpa using h
      have hg := gaps_xor (a :: y) (c :: f) h
      have hlast := last_xor y f a c hl
      have hlen : (gaps (a :: y)).length = (gaps (c :: f)).length := by
        rw [gaps_length, gaps_length, h]
      simp only [wxor, List.zipWith_cons_cons] at hg hlast ⊢
      simp only [marks, closing]
      rw [hg, hlast, List.zipWith_append hlen]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right]
      congr 2
      generalize y.getLastD a = u
      generalize f.getLastD c = v
      cases a <;> cases c <;> cases p <;> cases u <;> cases v <;> rfl

/-! ## 3. One removal -/

/-- Two marks in a row somewhere in the list. -/
def hasPair : List Bool → Bool
  | a :: b :: L => (a && b) || hasPair (b :: L)
  | _ => false

/-- Two marked gaps next to each other on the circle: two in a row in the list, or the first
gap and the closing gap. -/
def touch (L : List Bool) : Bool := hasPair L || (L.headD false && L.getLastD false)

theorem flips_snoc : ∀ (a : Bool) (w : Word) (z : Bool),
    flips (a :: (w ++ [z])) = flips (a :: w) + (if w.getLastD a = z then 0 else 1)
  | a, [], z => by simp [flips]
  | a, c :: w, z => by
    have ih := flips_snoc c w z
    have e : flips (a :: ((c :: w) ++ [z])) = (if a = c then 0 else 1) + flips (c :: (w ++ [z])) := rfl
    have e' : flips (a :: c :: w) = (if a = c then 0 else 1) + flips (c :: w) := rfl
    rw [e, e', ih, List.getLastD_cons]
    omega

theorem gaps_snoc : ∀ (a : Bool) (w : Word) (z : Bool),
    gaps (a :: (w ++ [z])) = gaps (a :: w) ++ [w.getLastD a != z]
  | a, [], z => rfl
  | a, c :: w, z => by
    have ih := gaps_snoc c w z
    have e : gaps (a :: ((c :: w) ++ [z])) = (a != c) :: gaps (c :: (w ++ [z])) := rfl
    have e' : gaps (a :: c :: w) = (a != c) :: gaps (c :: w) := rfl
    rw [e, e', ih, List.getLastD_cons]
    rfl

/-- The marks of a word are the ordinary gaps of the word with one more sign put after it:
the first sign, inverted when the target is odd. -/
theorem marks_ring (p a : Bool) (w : Word) : marks p (a :: w) = gaps (a :: (w ++ [a != p])) := by
  rw [gaps_snoc]; rfl

theorem count_ring (p a : Bool) (w : Word) :
    chosen (marks p (a :: w)) = flips (a :: (w ++ [a != p])) := by
  rw [marks_ring, chosen_gaps]

/-- Removing one sign that is not the first, with both ends held fixed: the number of changes
stays or falls by two, and it falls by two for some removal exactly when two gaps in a row are
marked. -/
theorem drop_step : ∀ (a z : Bool) (x : Word),
    (∀ u, u ∈ drops x → flips (a :: (u ++ [z])) = flips (a :: (x ++ [z])) ∨
        flips (a :: (u ++ [z])) + 2 = flips (a :: (x ++ [z]))) ∧
    ((∃ u, u ∈ drops x ∧ flips (a :: (u ++ [z])) + 2 = flips (a :: (x ++ [z]))) ↔
        hasPair (gaps (a :: (x ++ [z]))) = true)
  | a, z, [] => by
    constructor
    · intro u hu; simp [drops] at hu
    · simp [drops, gaps, hasPair]
  | a, z, b :: x => by
    obtain ⟨ih1, ih2⟩ := drop_step b z x
    obtain ⟨c, t, hy⟩ : ∃ c t, x ++ [z] = c :: t := by cases x <;> simp
    have e0 : flips (a :: ((b :: x) ++ [z])) =
        (if a = b then 0 else 1) + flips (b :: (x ++ [z])) := rfl
    have e1 : flips (b :: (x ++ [z])) = (if b = c then 0 else 1) + flips (c :: t) := by
      rw [hy]; rfl
    have e2 : flips (a :: (x ++ [z])) = (if a = c then 0 else 1) + flips (c :: t) := by
      rw [hy]; rfl
    have e3 : ∀ u : Word, flips (a :: ((b :: u) ++ [z])) =
        (if a = b then 0 else 1) + flips (b :: (u ++ [z])) := fun _ => rfl
    have g : hasPair (gaps (a :: ((b :: x) ++ [z]))) =
        (((a != b) && (b != c)) || hasPair (gaps (b :: (x ++ [z])))) := by
      show hasPair (gaps (a :: b :: (x ++ [z]))) = _
      rw [hy]; rfl
    constructor
    · intro u hu
      simp only [drops, List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨u', hu', rfl⟩
      · rw [e0, e1, e2]; cases a <;> cases b <;> cases c <;> simp <;> omega
      · rw [e0, e3]; have := ih1 u' hu'; omega
    · rw [g, Bool.or_eq_true, ← ih2]
      constructor
      · rintro ⟨u, hu, h⟩
        simp only [drops, List.mem_cons, List.mem_map] at hu
        rcases hu with rfl | ⟨u', hu', rfl⟩
        · left; rw [e0, e1, e2] at h; revert h
          cases a <;> cases b <;> cases c <;> simp <;> omega
        · right; exact ⟨u', hu', by rw [e0, e3] at h; omega⟩
      · rintro (h | ⟨u', hu', h⟩)
        · refine ⟨x, by simp [drops], ?_⟩
          rw [e0, e1, e2]; revert h
          cases a <;> cases b <;> cases c <;> simp <;> omega
        · exact ⟨b :: u', by simp only [drops, List.mem_cons, List.mem_map]; exact Or.inr ⟨u', hu', rfl⟩,
            by rw [e0, e3]; omega⟩

/-- Removing the first sign: the count stays or falls by two, and it falls by two exactly when the
first gap and the closing gap are both marked. -/
theorem first_drop (p a b : Bool) (w : Word) :
    (flips (b :: (w ++ [b != p])) = flips (a :: ((b :: w) ++ [a != p])) ∨
      flips (b :: (w ++ [b != p])) + 2 = flips (a :: ((b :: w) ++ [a != p]))) ∧
    (flips (b :: (w ++ [b != p])) + 2 = flips (a :: ((b :: w) ++ [a != p])) ↔
      ((a != b) && closing p (a :: b :: w)) = true) := by
  have e : flips (a :: ((b :: w) ++ [a != p])) =
      (if a = b then 0 else 1) + flips (b :: (w ++ [a != p])) := rfl
  rw [e, flips_snoc, flips_snoc]
  simp only [closing, List.getLastD_cons]
  generalize w.getLastD b = l
  generalize flips (b :: w) = F
  cases a <;> cases b <;> cases p <;> cases l <;> simp <;> omega

theorem drops_sub : ∀ (w v : Word), v ∈ drops w → v.Sublist w ∧ w.length = v.length + 1
  | [], v, h => by simp [drops] at h
  | a :: w, v, h => by
    simp only [drops, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩
    · exact ⟨List.sublist_cons_self a v, rfl⟩
    · obtain ⟨h1, h2⟩ := drops_sub w u hu
      exact ⟨h1.cons₂ a, by simp [h2]⟩

/-- The one-removal test, spelled out: the word and each word with one sign removed. -/
theorem robust_one (w : Word) (m : Nat) :
    Robust w m 1 ↔ m ≤ runs w ∧ ∀ v, v ∈ drops w → m ≤ runs v := by
  constructor
  · intro h
    refine ⟨h w (List.Sublist.refl w) (by omega), ?_⟩
    intro v hv
    obtain ⟨h1, h2⟩ := drops_sub w v hv
    exact h v h1 (by omega)
  · rintro ⟨h0, h1⟩ v hv hl
    have he := hv.length_le
    by_cases e : v.length = w.length
    · rw [hv.eq_of_length e]; exact h0
    · exact h1 v (one_drop hv (by omega))

/-- What one removal does to the number of marks, for a word of at least two signs. -/
theorem drop_marks (p a b : Bool) (w : Word) :
    (∀ v, v ∈ drops (a :: b :: w) → chosen (marks p v) = chosen (marks p (a :: b :: w)) ∨
        chosen (marks p v) + 2 = chosen (marks p (a :: b :: w))) ∧
    ((∃ v, v ∈ drops (a :: b :: w) ∧ chosen (marks p v) + 2 = chosen (marks p (a :: b :: w))) ↔
        touch (marks p (a :: b :: w)) = true) := by
  obtain ⟨l1, l2⟩ := drop_step a (a != p) (b :: w)
  obtain ⟨f1, f2⟩ := first_drop p a b w
  have ht : touch (marks p (a :: b :: w)) =
      (hasPair (marks p (a :: b :: w)) || ((a != b) && closing p (a :: b :: w))) := by
    have : marks p (a :: b :: w) = (a != b) :: (gaps (b :: w) ++ [closing p (a :: b :: w)]) := rfl
    rw [touch, this, List.headD_cons, List.getLastD_cons, List.getLastD_concat]
  have hd : ∀ v, v ∈ drops (a :: b :: w) ↔ v = b :: w ∨ ∃ u, u ∈ drops (b :: w) ∧ a :: u = v := by
    intro v
    have : drops (a :: b :: w) = (b :: w) :: (drops (b :: w)).map (List.cons a) := rfl
    rw [this, List.mem_cons, List.mem_map]
  rw [← marks_ring] at l2
  constructor
  · intro v hv
    rcases (hd v).mp hv with rfl | ⟨u, hu, rfl⟩
    · rw [count_ring, count_ring]; exact f1
    · rw [count_ring, count_ring]; exact l1 u hu
  · rw [ht, Bool.or_eq_true, ← l2, ← f2]
    constructor
    · rintro ⟨v, hv, h⟩
      rcases (hd v).mp hv with rfl | ⟨u, hu, rfl⟩
      · right; rw [count_ring, count_ring] at h; exact h
      · left; rw [count_ring, count_ring] at h; exact ⟨u, hu, h⟩
    · rintro (⟨u, hu, h⟩ | h)
      · exact ⟨a :: u, (hd _).mpr (Or.inr ⟨u, hu, rfl⟩), by rw [count_ring, count_ring]; exact h⟩
      · exact ⟨b :: w, (hd _).mpr (Or.inl rfl), by rw [count_ring, count_ring]; exact h⟩

/-- **N3.** A word passes the one-removal test for `m` exactly when it has at least `m + 2` marks,
or exactly `m` marks and no two marked gaps next to each other on the circle. There is no
hypothesis on the word or on `m`. -/
theorem one_removal (w : Word) (m : Nat) :
    Robust w m 1 ↔
      m + 2 ≤ chosen (marks (odd m) w) ∨
        (chosen (marks (odd m) w) = m ∧ touch (marks (odd m) w) = false) := by
  rw [robust_one]
  match w with
  | [] => simp [runs, drops, marks, chosen, touch, hasPair]; omega
  | [a] =>
    have hm := Nat.mod_two_eq_zero_or_one m
    rcases hm with hm | hm <;>
      simp [runs, seek, drops, marks, gaps, closing, chosen, touch, hasPair, odd, hm] <;> omega
  | a :: b :: w =>
    obtain ⟨d1, d2⟩ := drop_marks (odd m) a b w
    have hp := marks_parity a (b :: w) m
    rw [enough_iff]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases h2 : m + 2 ≤ chosen (marks (odd m) (a :: b :: w))
      · exact Or.inl h2
      · refine Or.inr ⟨by omega, ?_⟩
        cases ht : touch (marks (odd m) (a :: b :: w)) with
        | false => rfl
        | true =>
          obtain ⟨v, hv, h⟩ := d2.mpr ht
          have := (enough_iff v m).mp (h1 v hv)
          omega
    · intro h
      refine ⟨by omega, ?_⟩
      intro v hv
      rw [enough_iff]
      rcases d1 v hv with e | e
      · omega
      · rcases h with h | ⟨h, ht⟩
        · omega
        · have := d2.mp ⟨v, hv, e⟩
          rw [ht] at this
          exact absurd this (by simp)

/-! ## 4. Any number of removals, on the list of run lengths

`expand b xs` is the word whose runs have the lengths `xs`, starting with sign `b`. A selection is a
list of flags, one for each run. -/

/-- No two selected entries in a row. `prev` says whether the entry before the list is selected. -/
def Spaced : Bool → List Bool → Prop
  | _, [] => True
  | prev, a :: A => (prev = true → a = false) ∧ Spaced a A

/-- Selected entries other than the last entry. -/
def body : List Bool → Nat
  | a :: b :: A => (if a then 1 else 0) + body (b :: A)
  | _ => 0

/-- Selected entries that are neither the first nor the last entry. -/
def inner : List Bool → Nat
  | [] => 0
  | _ :: A => body A

/-- From each stretch of selected entries keep every other one. With `prev` false the first
of the list may be kept, with `prev` true it is given up. -/
def thin : Bool → List Bool → List Bool
  | _, [] => []
  | prev, s :: S => (s && !prev) :: thin (s && !prev) S

theorem thin_len : ∀ (S : List Bool) (prev : Bool), (thin prev S).length = S.length
  | [], _ => rfl
  | s :: S, prev => by simp [thin, thin_len S]

theorem thin_spaced : ∀ (S : List Bool) (prev : Bool), Spaced prev (thin prev S)
  | [], _ => trivial
  | s :: S, prev => ⟨by intro h; simp [h], thin_spaced S _⟩

theorem spaced_mono {p p' : Bool} {A : List Bool} (hp : p' = true → p = true)
    (h : Spaced p A) : Spaced p' A := by
  cases A with
  | nil => trivial
  | cons a A => exact ⟨fun e => h.1 (hp e), h.2⟩

theorem thin_flagged : ∀ (xs : List Nat) (S : List Bool) (prev : Bool),
    flagged xs (thin prev S) ≤ flagged xs S
  | [], S, prev => by simp
  | a :: xs, [], prev => by simp [thin]
  | a :: xs, s :: S, prev => by
    have ih := thin_flagged xs S (s && !prev)
    cases s <;> cases prev <;> simp [thin] at ih ⊢ <;> omega

/-- The greedy count cannot tell a selection from its thinned form. The count looks for the
sign of the first run when `prev` is false and for the other sign when `prev` is true. -/
theorem seek_thin : ∀ (xs : List Nat), Above 0 xs → ∀ (l prev : Bool) (S : List Bool),
    seek (if prev then !l else l) (expand l (emptied xs (thin prev S))) =
      seek (if prev then !l else l) (expand l (emptied xs S))
  | [], _, l, prev, S => by simp
  | a :: xs, hx, l, prev, [] => by simp [thin]
  | a :: xs, hx, l, prev, s :: S => by
    obtain ⟨ha, hx'⟩ := (above_cons ..).mp hx
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have i1 := seek_thin xs hx' (!l) false S
    have i2 := seek_thin xs hx' (!l) true S
    have k1 := BlockingSets.seek_skip l (a' + 1) (emptied xs (thin false S))
    have k2 := BlockingSets.seek_skip l (a' + 1) (emptied xs S)
    cases s <;> cases prev <;>
      simp only [thin, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, BlockingSets.emptied_cons_cons, if_true, if_false,
        Bool.false_eq_true, seek_pos, expand_zero, Bool.not_not] at i1 i2 ⊢
    · rw [i1]
    · rw [k1, k2, i1]
    · exact i2
    · rw [k1, i1]

theorem runs_le_seek (w : Word) (c : Bool) : runs w ≤ 1 + seek c w := by
  cases w with
  | nil => simp [runs]
  | cons h t => cases h <;> cases c <;> simp [runs, seek] <;> omega

theorem low_seek (w : Word) (m : Nat) (hm : 2 ≤ m) (hr : runs w < m) : ∃ c, 1 + seek c w < m := by
  cases w with
  | nil => exact ⟨true, by simp [seek]; omega⟩
  | cons h t => exact ⟨!h, by cases h <;> simp [runs, seek] at hr ⊢ <;> omega⟩

theorem body_false (A : List Bool) : body (false :: A) = body A := by
  cases A <;> simp [body]

/-- The greedy count for the sign of the first run, on a spaced selection. -/
theorem seek_count : ∀ (xs : List Nat) (l : Bool) (A : List Bool), Above 0 xs →
    A.length = xs.length → Spaced false A →
    seek l (expand l (emptied xs A)) + chosen A + body A = xs.length
  | [], l, [], _, _, _ => by simp [expand, seek, chosen, body]
  | [], _, _ :: _, _, hl, _ => by simp at hl
  | _ :: _, _, [], _, hl, _ => by simp at hl
  | a :: xs, l, false :: A, hx, hl, hs => by
    obtain ⟨ha, hx'⟩ := (above_cons ..).mp hx
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have ih := seek_count xs (!l) A hx' (by simpa using hl) hs.2
    simp only [BlockingSets.emptied_cons_cons, Bool.false_eq_true, if_false, seek_pos, body_false,
      chosen, List.length_cons]
    omega
  | [a], l, [true], _, _, _ => by simp [expand, seek, chosen, body]
  | [_], _, true :: _ :: _, _, hl, _ => by simp at hl
  | _ :: _ :: _, _, [true], _, hl, _ => by simp at hl
  | a :: a1 :: xs, l, true :: s1 :: A, hx, hl, hs => by
    obtain ⟨ha, hx1⟩ := (above_cons ..).mp hx
    obtain ⟨ha1, hx'⟩ := (above_cons ..).mp hx1
    have h1 : s1 = false := hs.2.1 rfl
    subst h1
    have ih := seek_count xs l A hx' (by simpa using hl) hs.2.2
    have k := BlockingSets.seek_skip (!l) a1 (emptied xs A)
    rw [Bool.not_not] at k
    have eb : body (true :: false :: A) = 1 + body (false :: A) := rfl
    simp only [BlockingSets.emptied_cons_cons, Bool.false_eq_true, if_false, if_true, expand_zero,
      k, eb, body_false, chosen, List.length_cons]
    omega

/-- The run count left by a spaced selection: each selected run costs one, and one more when it
is neither the first nor the last run. -/
theorem runs_count (xs : List Nat) (l : Bool) (A : List Bool) (hx : Above 0 xs)
    (hl : A.length = xs.length) (hs : Spaced false A) :
    runs (expand l (emptied xs A)) + chosen A + inner A = xs.length := by
  match xs, A, hx, hl, hs with
  | [], [], _, _, _ => simp [expand, runs, chosen, inner]
  | [], _ :: _, _, hl, _ => simp at hl
  | _ :: _, [], _, hl, _ => simp at hl
  | a :: xs, false :: A, hx, hl, hs =>
    obtain ⟨ha, hx'⟩ := (above_cons ..).mp hx
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h := seek_count xs (!l) A hx' (by simpa using hl) hs.2
    simp only [BlockingSets.emptied_cons_cons, Bool.false_eq_true, if_false, runs_pos, chosen,
      inner, List.length_cons]
    omega
  | [a], [true], _, _, _ => simp [expand, runs, chosen, inner, body]
  | [_], true :: _ :: _, _, hl, _ => simp at hl
  | _ :: _ :: _, [true], _, hl, _ => simp at hl
  | a :: a1 :: xs, true :: s1 :: A, hx, hl, hs =>
    obtain ⟨ha, hx1⟩ := (above_cons ..).mp hx
    obtain ⟨ha1, hx'⟩ := (above_cons ..).mp hx1
    obtain ⟨a', rfl⟩ : ∃ a', a1 = a' + 1 := ⟨a1 - 1, by omega⟩
    have h1 : s1 = false := hs.2.1 rfl
    subst h1
    have h := seek_count xs l A hx' (by simpa using hl) hs.2.2
    simp only [BlockingSets.emptied_cons_cons, Bool.false_eq_true, if_false, if_true, expand_zero,
      runs_pos, Bool.not_not, chosen, inner, body_false, List.length_cons]
    omega

/-- **The line form.** With all runs nonempty and `m` at least 2: the word keeps `m` runs under
every loss of at most `q` signs exactly when every selection of runs, no two in a row, that holds
at most `q` signs leaves `m` runs. -/
theorem spaced_blocking (b : Bool) (xs : List Nat) (m q : Nat) (hx : Above 0 xs) (hm : 2 ≤ m) :
    Robust (expand b xs) m q ↔
      ∀ A : List Bool, A.length = xs.length → Spaced false A → flagged xs A ≤ q →
        m + chosen A + inner A ≤ xs.length := by
  constructor
  · intro h A hl hs hq
    have hb := (blocking_sets b xs m q).mp h A
    have hc := runs_count xs b A hx hl hs
    by_cases hr : runs (expand b (emptied xs A)) < m
    · have := hb hr; omega
    · omega
  · intro h
    rw [robust_expand]
    intro ys ht hsum
    by_cases hr : m ≤ runs (expand b ys)
    · exact hr
    · exfalso
      have hsame := BlockingSets.runs_same (BlockingSets.mask_same ht) b
      have hcost := BlockingSets.mask_cost ht
      have hlen : (BlockingSets.mask ys).length = xs.length := by
        simp [BlockingSets.mask, thin_length ht]
      obtain ⟨c, hc⟩ := low_seek (expand b (emptied xs (BlockingSets.mask ys))) m hm (by omega)
      have hcp : (if (c != b) then !b else b) = c := by cases c <;> cases b <;> rfl
      have h1 := seek_thin xs hx b (c != b) (BlockingSets.mask ys)
      rw [hcp] at h1
      have h2 := runs_le_seek (expand b (emptied xs (thin (c != b) (BlockingSets.mask ys)))) c
      have h3 := runs_count xs b (thin (c != b) (BlockingSets.mask ys)) hx
        (by rw [thin_len, hlen]) (spaced_mono (by simp) (thin_spaced _ _))
      have h4 := thin_flagged xs (BlockingSets.mask ys) (c != b)
      have h5 := h (thin (c != b) (BlockingSets.mask ys)) (by rw [thin_len, hlen])
        (spaced_mono (by simp) (thin_spaced _ _)) (by omega)
      omega

/-! ## 5. The circle form -/

/-- A selection on the circle with no two selected neighbours: none in a row, and not both the
first and the last. A single entry is its own neighbour and cannot be selected. -/
def Ring (A : List Bool) : Prop :=
  Spaced false A ∧ (A.headD false && A.getLastD false) = false

/-- Join the first and the last run into one stretch. -/
def pooled : List Nat → List Nat
  | [] => []
  | x :: xs => if xs = [] then [] else (x + xs.getLastD 0) :: xs.dropLast

/-- The stretches between marked gaps, as lengths in order. When the run count has the parity of
`m` the closing gap is marked and the stretches are the runs. Otherwise the closing gap is not
marked and the last run joins the first. -/
def arcs (m : Nat) (xs : List Nat) : List Nat :=
  if xs.length % 2 = m % 2 then xs else pooled xs

theorem snoc_cases {α : Type} (l : List α) : l = [] ∨ ∃ L b, l = L ++ [b] := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨L, b, by simpa using h⟩

theorem pooled_snoc (x0 xl : Nat) (mid : List Nat) :
    pooled (x0 :: (mid ++ [xl])) = (x0 + xl) :: mid := by
  simp [pooled, List.getLastD_concat]

theorem pooled_length (xs : List Nat) : (pooled xs).length = xs.length - 1 := by
  cases xs with
  | nil => rfl
  | cons x t =>
    rcases snoc_cases t with rfl | ⟨L, b, rfl⟩
    · rfl
    · rw [pooled_snoc]; simp

theorem chosen_body : ∀ A : List Bool,
    chosen A = body A + (if A.getLastD false then 1 else 0)
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: b :: A => by
    have ih := chosen_body (b :: A)
    have e : body (a :: b :: A) = (if a then 1 else 0) + body (b :: A) := rfl
    rw [List.getLastD_cons] at ih ⊢
    rw [List.getLastD_cons]
    simp only [chosen] at ih ⊢
    rw [e]; omega

theorem body_snoc : ∀ (A : List Bool) (z : Bool), body (A ++ [z]) = chosen A
  | [], z => rfl
  | [a], z => by cases a <;> rfl
  | a :: a2 :: A, z => by
    have ih := body_snoc (a2 :: A) z
    have e : body ((a :: a2 :: A) ++ [z]) = (if a then 1 else 0) + body ((a2 :: A) ++ [z]) := rfl
    rw [e, ih]; rfl

theorem spaced_snoc : ∀ (A : List Bool) (p z : Bool),
    Spaced p (A ++ [z]) ↔ Spaced p A ∧ (A.getLastD p = true → z = false)
  | [], p, z => by simp [Spaced]
  | a :: A, p, z => by
    have ih := spaced_snoc A a z
    simp only [List.cons_append, Spaced, ih, List.getLastD_cons, and_assoc]

theorem flagged_snoc : ∀ (xs : List Nat) (A : List Bool) (x : Nat) (a : Bool),
    xs.length = A.length →
    flagged (xs ++ [x]) (A ++ [a]) = flagged xs A + (if a then x else 0)
  | [], [], x, a, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: xs, s :: A, x, a, h => by
    have ih := flagged_snoc xs A x a (by simpa using h)
    simp only [List.cons_append, BlockingSets.flagged_cons_cons, ih]
    omega

theorem lastD_false {A : List Bool} (h : A.getLastD true = false) : A.getLastD false = false := by
  cases A with
  | nil => simp at h
  | cons a A => rw [List.getLastD_cons] at h ⊢; exact h

theorem lastD_true {A : List Bool} (hA : A ≠ []) (h : A.getLastD true = true) :
    A.getLastD false = true := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a A => rw [List.getLastD_cons] at h ⊢; exact h

theorem chosen_last {A : List Bool} (hA : A ≠ []) (h : A.getLastD true = true) :
    chosen A = body A + 1 := by
  have hc := chosen_body A
  rw [lastD_true hA h] at hc
  simpa using hc

theorem ring_count (a : Bool) (A : List Bool) :
    chosen (a :: A) =
      (if a then 1 else 0) + inner (a :: A) + (if A.getLastD false then 1 else 0) := by
  have h := chosen_body A
  simp only [chosen, inner]
  omega

/-- The runs are the stretches: line form against circle form. -/
theorem closed_case (xs : List Nat) (m q : Nat) (hm : 2 ≤ m) (hp : xs.length % 2 = m % 2) :
    (∀ A : List Bool, A.length = xs.length → Spaced false A → flagged xs A ≤ q →
        m + chosen A + inner A ≤ xs.length) ↔
    (∀ A : List Bool, A.length = xs.length → Ring A → flagged xs A ≤ q →
        m + 2 * chosen A ≤ xs.length) := by
  constructor
  · intro h A hl hr hq
    have h1 := h A hl hr.1 hq
    have h2 : chosen A ≤ inner A + 1 := by
      cases A with
      | nil => simp [chosen]
      | cons a A' =>
        have hc := ring_count a A'
        have h3 := hr.2
        rw [List.headD_cons, List.getLastD_cons] at h3
        cases a with
        | false =>
          simp only [Bool.false_eq_true, if_false] at hc
          split at hc <;> omega
        | true =>
          have h4 : A'.getLastD true = false := by simpa using h3
          rw [lastD_false h4] at hc
          simp at hc
          omega
    omega
  · intro h S hl hs hq
    cases S with
    | nil =>
      have := h [] hl ⟨trivial, rfl⟩ hq
      simpa [chosen, inner] using this
    | cons s S' =>
      by_cases hr : (s && S'.getLastD s) = false
      · have h1 := h (s :: S') hl ⟨hs, by rw [List.headD_cons, List.getLastD_cons]; exact hr⟩ hq
        have h2 := ring_count s S'
        omega
      · have hs1 : s = true := by cases s <;> simp at hr ⊢
        subst hs1
        have hl1 : S'.getLastD true = true := by simpa using hr
        cases xs with
        | nil => simp at hl
        | cons x xs' =>
          have hq' : flagged (x :: xs') (false :: S') ≤ q := by
            simp only [BlockingSets.flagged_cons_cons] at hq ⊢
            simp at hq ⊢; omega
          have hA := h (false :: S') (by simpa using hl)
            ⟨⟨by simp, spaced_mono (by simp) hs.2⟩, by simp⟩ hq'
          have e1 : chosen (true :: S') = 1 + chosen S' := by simp [chosen]
          have e2 : chosen (false :: S') = chosen S' := by simp [chosen]
          have e3 : inner (true :: S') = body S' := rfl
          rw [e2] at hA
          rw [e1, e3]
          cases S' with
          | nil =>
            simp only [List.length_cons, List.length_nil] at hl hA ⊢
            omega
          | cons t S'' =>
            have hc := chosen_last (A := t :: S'') (by simp) hl1
            omega

/-- The first and the last run form one stretch: line form against circle form. -/
theorem open_case (xs : List Nat) (m q : Nat) (hm : 2 ≤ m) (hp : ¬ xs.length % 2 = m % 2) :
    (∀ A : List Bool, A.length = xs.length → Spaced false A → flagged xs A ≤ q →
        m + chosen A + inner A ≤ xs.length) ↔
    (∀ A : List Bool, A.length = (pooled xs).length → Ring A → flagged (pooled xs) A ≤ q →
        m + 2 * chosen A ≤ (pooled xs).length) := by
  cases xs with
  | nil =>
    constructor
    · intro h
      have := h [] rfl trivial (by simp)
      simp [chosen, inner] at this; omega
    · intro h
      have := h [] rfl ⟨trivial, rfl⟩ (by simp [pooled])
      simp [chosen, pooled] at this; omega
  | cons x0 t =>
    rcases snoc_cases t with rfl | ⟨mid, xl, rfl⟩
    · constructor
      · intro h
        have := h [false] rfl ⟨by simp, trivial⟩ (by simp)
        simp [chosen, inner, body] at this; omega
      · intro h
        have := h [] rfl ⟨trivial, rfl⟩ (by simp [pooled])
        simp [chosen, pooled] at this; omega
    · rw [pooled_snoc]
      simp only [List.length_cons, List.length_append, List.length_nil] at hp ⊢
      constructor
      · intro h A hl hr hq
        cases A with
        | nil => simp at hl
        | cons a0 Am =>
          have hlm : mid.length = Am.length := by simp at hl; omega
          obtain ⟨hr1, hr2⟩ := hr
          rw [List.headD_cons, List.getLastD_cons] at hr2
          have hsp : Spaced false (a0 :: (Am ++ [a0])) :=
            ⟨by simp, (spaced_snoc Am a0 a0).mpr ⟨hr1.2, fun hlast => by
              rw [hlast] at hr2; simpa using hr2⟩⟩
          have hcost : flagged (x0 :: (mid ++ [xl])) (a0 :: (Am ++ [a0])) ≤ q := by
            simp only [BlockingSets.flagged_cons_cons, flagged_snoc mid Am xl a0 hlm] at hq ⊢
            cases a0 <;> simp at hq ⊢ <;> omega
          have h1 := h (a0 :: (Am ++ [a0])) (by simp; omega) hsp hcost
          simp only [chosen, chosen_append, inner, body_snoc] at h1 ⊢
          omega
      · intro h S hl hs hq
        cases S with
        | nil => simp at hl
        | cons s0 S1 =>
          rcases snoc_cases S1 with rfl | ⟨Sm, sl, rfl⟩
          · simp at hl
          · have hlm : mid.length = Sm.length := by simp at hl; omega
            obtain ⟨hsm, hsl⟩ := (spaced_snoc Sm s0 sl).mp hs.2
            have hring : Ring ((s0 && sl) :: Sm) := by
              refine ⟨⟨by simp, spaced_mono (fun e => by simp at e; exact e.1) hsm⟩, ?_⟩
              rw [List.headD_cons, List.getLastD_cons]
              cases s0 with
              | false => rfl
              | true =>
                cases sl with
                | false => rfl
                | true =>
                  show (true && Sm.getLastD true) = false
                  cases hlast : Sm.getLastD true with
                  | false => rfl
                  | true => exact absurd (hsl hlast) (by simp)
            have hcost : flagged ((x0 + xl) :: mid) ((s0 && sl) :: Sm) ≤ q := by
              simp only [BlockingSets.flagged_cons_cons, flagged_snoc mid Sm xl sl hlm] at hq ⊢
              cases s0 <;> cases sl <;> simp at hq ⊢ <;> omega
            have h1 := h ((s0 && sl) :: Sm) (by simp; omega) hring hcost
            simp only [chosen, chosen_append, inner, body_snoc] at h1 ⊢
            cases s0 <;> cases sl <;> simp at h1 ⊢ <;> omega

/-- **Claim C, on run lengths.** Take a word with nonempty runs of lengths `xs` and a target `m`
of at least 2. The word keeps `m` runs under every loss of at most `q` signs exactly when, for every
choice of stretches with no two neighbours on the circle and at most `q` signs in total, the
number of stretches less twice the number chosen is still at least `m`. -/
theorem circle_runs (b : Bool) (xs : List Nat) (m q : Nat) (hx : Above 0 xs) (hm : 2 ≤ m) :
    Robust (expand b xs) m q ↔
      ∀ A : List Bool, A.length = (arcs m xs).length → Ring A → flagged (arcs m xs) A ≤ q →
        m + 2 * chosen A ≤ (arcs m xs).length := by
  rw [spaced_blocking b xs m q hx hm]
  unfold arcs
  split
  · next hp => exact closed_case xs m q hm hp
  · next hp => exact open_case xs m q hm hp

/-! ## 6. The same statement for a word -/

/-- Lengthen the first run by one. -/
def bump : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: xs

/-- The lengths of the runs of a word, in order. -/
def rle : Word → List Nat
  | [] => []
  | [_] => [1]
  | a :: b :: w => if a = b then bump (rle (b :: w)) else 1 :: rle (b :: w)

theorem rle_spec : ∀ (a : Bool) (w : Word),
    expand a (rle (a :: w)) = a :: w ∧ Above 0 (rle (a :: w)) ∧ rle (a :: w) ≠ []
  | a, [] => ⟨rfl, by simp [rle, Above], by simp [rle]⟩
  | a, b :: w => by
    obtain ⟨h1, h2, h3⟩ := rle_spec b w
    by_cases e : a = b
    · subst e
      have hr : rle (a :: a :: w) = bump (rle (a :: w)) := by simp [rle]
      rw [hr]
      cases hx : rle (a :: w) with
      | nil => exact absurd hx h3
      | cons x xs =>
        rw [hx] at h1 h2
        refine ⟨?_, ?_, by simp [bump]⟩
        · show List.replicate (x + 1) a ++ expand (!a) xs = a :: a :: w
          rw [List.replicate_succ, List.cons_append]
          exact congrArg (List.cons a) h1
        · obtain ⟨_, h4⟩ := (above_cons ..).mp h2
          exact (above_cons ..).mpr ⟨Nat.succ_pos x, h4⟩
    · have hr : rle (a :: b :: w) = 1 :: rle (b :: w) := by simp [rle, e]
      have hb : (!a) = b := by cases a <;> cases b <;> simp_all
      rw [hr]
      refine ⟨?_, (above_cons ..).mpr ⟨Nat.one_pos, h2⟩, by simp⟩
      show [a] ++ expand (!a) (rle (b :: w)) = a :: b :: w
      rw [hb, h1]; rfl

/-- The list of run lengths has one entry for each run. -/
theorem rle_length : ∀ w : Word, (rle w).length = runs w
  | [] => rfl
  | a :: w => by
    obtain ⟨h1, h2, _⟩ := rle_spec a w
    have c := runs_cap a (rle (a :: w))
    have f := (runs_full a (rle (a :: w))).mpr h2
    rw [h1] at c f
    omega

/-- The number of stretches is the number of marks of N1. -/
theorem arcs_length (w : Word) (m : Nat) :
    (arcs m (rle w)).length = chosen (marks (odd m) w) := by
  cases w with
  | nil => simp [arcs, rle, pooled, marks, chosen]
  | cons a w =>
    rw [marks_count, ← rle_length]
    unfold arcs
    split
    · rfl
    · exact pooled_length _

/-- **Claim C.** A word keeps `m` runs, `m` at least 2, under every loss of at most `q` signs
exactly when every choice of stretches, no two neighbours on the circle, holding at most `q` signs
in total, leaves at least `m` when twice the number chosen is taken from the number of
stretches. By `arcs_length` the number of stretches is the number of marks. -/
theorem circle (w : Word) (m q : Nat) (hm : 2 ≤ m) :
    Robust w m q ↔
      ∀ A : List Bool, A.length = (arcs m (rle w)).length → Ring A →
        flagged (arcs m (rle w)) A ≤ q → m + 2 * chosen A ≤ (arcs m (rle w)).length := by
  cases w with
  | nil => exact circle_runs true [] m q (by simp [Above]) hm
  | cons a w =>
    obtain ⟨he, hx, _⟩ := rle_spec a w
    have h := circle_runs a (rle (a :: w)) m q hx hm
    rw [he] at h
    exact h

/-- **Claim C, as a failure witness.** The word fails the test exactly when some choice of
stretches, no two neighbours, holds at most `q` signs and leaves fewer than `m`. -/
theorem circle_fails (w : Word) (m q : Nat) (hm : 2 ≤ m) :
    ¬ Robust w m q ↔
      ∃ A : List Bool, A.length = (arcs m (rle w)).length ∧ Ring A ∧
        flagged (arcs m (rle w)) A ≤ q ∧ (arcs m (rle w)).length < m + 2 * chosen A := by
  rw [circle w m q hm]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro A hl hr hq
    apply Nat.le_of_not_lt
    intro hlt
    exact hne ⟨A, hl, hr, hq, hlt⟩
  · rintro ⟨A, hl, hr, hq, hlt⟩ h
    have := h A hl hr hq
    omega

/-! ## 7. Small checks of the definitions, by evaluation -/

-- A A B A B B, target 4: marks on gaps 2, 3, 4 and, since the last sign differs from the first, on
-- the closing gap. Four marks, and the stretches are the four runs.
example : marks (odd 4) [true, true, false, true, false, false] =
    [false, true, true, true, false, true] := by decide
example : rle [true, true, false, true, false, false] = [2, 1, 1, 2] := by decide
example : arcs 4 (rle [true, true, false, true, false, false]) = [2, 1, 1, 2] := by decide
-- Target 3: the closing gap is twisted and loses its mark. Three marks, and the last run joins
-- the first.
example : marks (odd 3) [true, true, false, true, false, false] =
    [false, true, true, true, false, false] := by decide
example : arcs 3 (rle [true, true, false, true, false, false]) = [4, 1, 1] := by decide
example : touch [false, true, true, true, false, false] = true := by decide
example : touch [true, false, false, true] = true := by decide
example : touch [true, false, true, false] = false := by decide

end QuillCircle

#print axioms QuillCircle.marks_count
#print axioms QuillCircle.enough_iff
#print axioms QuillCircle.marks_xor
#print axioms QuillCircle.one_removal
#print axioms QuillCircle.spaced_blocking
#print axioms QuillCircle.circle_runs
#print axioms QuillCircle.arcs_length
#print axioms QuillCircle.circle
#print axioms QuillCircle.circle_fails
