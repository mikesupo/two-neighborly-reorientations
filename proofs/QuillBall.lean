/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Alternating change of signs and Hamming distance.
-/
import QuillTotal
open PaperII QuillCircle

namespace QuillBall

/-! ## 1. Hamming distance, defined independently -/

/-- Hamming distance: positions where the words differ, plus the difference in length. -/
def ham : Word → Word → Nat
  | [], v => v.length
  | _ :: u, [] => u.length + 1
  | a :: u, b :: v => (if a = b then 0 else 1) + ham u v

theorem ham_cons (a b : Bool) (u v : Word) :
    ham (a :: u) (b :: v) = (if a = b then 0 else 1) + ham u v := rfl

theorem ham_self : ∀ u : Word, ham u u = 0
  | [] => rfl
  | a :: u => by rw [ham_cons, if_pos rfl, ham_self u]

theorem ham_comm : ∀ u v : Word, ham u v = ham v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    rw [ham_cons, ham_cons, ham_comm u v]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]

theorem ham_le : ∀ u v : Word, u.length = v.length → ham u v ≤ v.length
  | [], [] => fun _ => Nat.le_refl 0
  | [], _ :: _ => fun h => by simp at h
  | _ :: _, [] => fun h => by simp at h
  | a :: u, b :: v => fun h => by
    have := ham_le u v (by simpa using h)
    rw [ham_cons, List.length_cons]
    split <;> omega

theorem ham_eq_zero : ∀ u v : Word, u.length = v.length → ham u v = 0 → u = v
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => fun h => by simp at h
  | _ :: _, [] => fun h => by simp at h
  | a :: u, b :: v => fun h h0 => by
    rw [ham_cons] at h0
    by_cases e : a = b
    · rw [if_pos e] at h0
      rw [e, ham_eq_zero u v (by simpa using h) (by omega)]
    · rw [if_neg e] at h0; omega

/-! ## 2. The alternating word and XOR -/

/-- The alternating word of length n starting with b. -/
def alt (b : Bool) : Nat → Word
  | 0 => []
  | n + 1 => b :: alt (!b) n

theorem alt_length (b : Bool) : ∀ n : Nat, (alt b n).length = n
  | 0 => rfl
  | n + 1 => by simp [alt, alt_length (!b) n]

/-- The two alternating words of a length are complements of each other. -/
theorem alt_not (b : Bool) : ∀ n : Nat, alt (!b) n = (alt b n).map (fun x => !x)
  | 0 => rfl
  | n + 1 => by
    have ih := alt_not (!b) n
    rw [Bool.not_not] at ih
    show (!b) :: alt (!!b) n = (!b) :: (alt (!b) n).map (fun x => !x)
    rw [Bool.not_not, ih]

theorem wxor_cons (a b : Bool) (y f : Word) : wxor (a :: y) (b :: f) = (a != b) :: wxor y f := rfl

theorem wxor_length : ∀ y f : Word, y.length = f.length → (wxor y f).length = y.length := by
  intro y f h
  simp [wxor, List.length_zipWith, h]

/-- **XOR is an involution** (with a word of the same length). -/
theorem xor_invol : ∀ y f : Word, y.length = f.length → wxor (wxor y f) f = y
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp at h
  | _ :: _, [] => fun h => by simp at h
  | a :: y, b :: f => fun h => by
    rw [wxor_cons, wxor_cons, xor_invol y f (by simpa using h)]
    cases a <;> cases b <;> rfl

/-- **XOR preserves Hamming distance** (all three words of one length). -/
theorem ham_xor : ∀ u v f : Word, u.length = f.length → v.length = f.length →
    ham (wxor u f) (wxor v f) = ham u v
  | [], [], [] => fun _ _ => rfl
  | [], _, _ :: _ => fun h => by simp at h
  | _ :: _, _, [] => fun h => by simp at h
  | [], _ :: _, [] => fun _ h => by simp at h
  | a :: u, [], b :: f => fun _ h => by simp at h
  | a :: u, c :: v, b :: f => fun hu hv => by
    rw [wxor_cons, wxor_cons, ham_cons, ham_cons,
      ham_xor u v f (by simpa using hu) (by simpa using hv)]
    cases a <;> cases b <;> cases c <;> rfl

/-- **Alternating XOR is an involution**, for either alternating word. -/
theorem alt_invol (b : Bool) (n : Nat) (z : Word) (hz : z.length = n) :
    wxor (wxor z (alt b n)) (alt b n) = z :=
  xor_invol z (alt b n) (by rw [alt_length, hz])

/-- **Alternating XOR preserves Hamming distance**, for either alternating word. -/
theorem alt_ham (b : Bool) (n : Nat) (u v : Word) (hu : u.length = n) (hv : v.length = n) :
    ham (wxor u (alt b n)) (wxor v (alt b n)) = ham u v :=
  ham_xor u v (alt b n) (by rw [alt_length, hu]) (by rw [alt_length, hv])

theorem alt_xor_length (b : Bool) (n : Nat) (u : Word) (hu : u.length = n) :
    (wxor u (alt b n)).length = n := by
  rw [wxor_length u (alt b n) (by rw [alt_length, hu]), hu]

/-! ## 3. Runs after alternating XOR -/

theorem flips_alt : ∀ (b a : Bool) (w : Word),
    flips (a :: w) + flips (wxor (a :: w) (alt b (w.length + 1))) = w.length
  | b, a, [] => by cases a <;> cases b <;> rfl
  | b, a, c :: w => by
    have ih := flips_alt (!b) c w
    have e1 : wxor (a :: c :: w) (alt b ((c :: w).length + 1)) =
        (a != b) :: wxor (c :: w) (alt (!b) (w.length + 1)) := by
      show (a != b) :: wxor (c :: w) (alt (!b) ((c :: w).length)) = _
      rfl
    have e2 : wxor (c :: w) (alt (!b) (w.length + 1)) =
        (c != !b) :: wxor w (alt (!!b) w.length) := rfl
    rw [e1, List.length_cons]
    rw [e2] at ih ⊢
    simp only [flips] at ih ⊢
    cases a <;> cases b <;> cases c <;> simp_all <;> omega

/-- **Runs after alternating XOR.** For a nonempty word w of length n,
runs w + runs (w XOR alt b n) = n + 1: each inner gap changes sign in exactly one of the two. -/
theorem runs_alt (b : Bool) (w : Word) (hw : w ≠ []) :
    runs w + runs (wxor w (alt b w.length)) = w.length + 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    have h : flips (a :: w) + flips ((a != b) :: wxor w (alt (!b) w.length)) = w.length :=
      flips_alt b a w
    show runs (a :: w) + runs ((a != b) :: wxor w (alt (!b) w.length)) = w.length + 1 + 1
    rw [runs_flips, runs_flips]
    omega

/-! ## 4. Substitution to deletion: the common subsequence -/

/-- The letters at the positions where u and v agree. -/
def agree : Word → Word → Word
  | a :: u, b :: v => if a = b then a :: agree u v else agree u v
  | _, _ => []

theorem agree_sub_left : ∀ u v : Word, (agree u v).Sublist u
  | [], _ => List.Sublist.slnil
  | _ :: _, [] => List.nil_sublist _
  | a :: u, b :: v => by
    show (if a = b then a :: agree u v else agree u v).Sublist (a :: u)
    split
    · exact (agree_sub_left u v).cons₂ a
    · exact (agree_sub_left u v).cons a

theorem agree_sub_right : ∀ u v : Word, (agree u v).Sublist v
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.Sublist.slnil
  | a :: u, b :: v => by
    show (if a = b then a :: agree u v else agree u v).Sublist (b :: v)
    split
    · rename_i h; rw [h]; exact (agree_sub_right u v).cons₂ b
    · exact (agree_sub_right u v).cons b

theorem agree_len : ∀ u v : Word, u.length = v.length → (agree u v).length + ham u v = v.length
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp at h
  | _ :: _, [] => fun h => by simp at h
  | a :: u, b :: v => fun h => by
    have ih := agree_len u v (by simpa using h)
    show (if a = b then a :: agree u v else agree u v).length + ham (a :: u) (b :: v) = _
    rw [ham_cons, List.length_cons]
    by_cases e : a = b
    · rw [if_pos e, if_pos e, List.length_cons]; omega
    · rw [if_neg e, if_neg e]; omega

/-- **Robust gives the Hamming ball.** If every deletion of at most two letters of y leaves at
least t runs, then every word of the length of y within Hamming distance two of y has at least
t runs: the letters where they agree form a common subsequence. -/
theorem ball_of_robust (y : Word) (t : Nat) (h : Robust y t 2) :
    ∀ u : Word, u.length = y.length → ham u y ≤ 2 → t ≤ runs u := by
  intro u hu hd
  have hl := agree_len u y hu
  exact Nat.le_trans (h (agree u y) (agree_sub_right u y) (by omega))
    (runs_mono (agree_sub_left u y))

/-! ## 5. Deletion to substitution: the extension argument -/

theorem runs_cc (c : Bool) (x : Word) : runs (c :: c :: x) = runs (c :: x) := by
  cases c <;> simp [runs, seek]

theorem runs_ca (c a : Bool) (x : Word) :
    runs (c :: a :: x) = runs (a :: x) + (if c = a then 0 else 1) := by
  cases c <;> cases a <;> simp [runs, seek] <;> omega

theorem ham_cons_le (a b : Bool) (u y : Word) : ham (a :: u) (b :: y) ≤ 1 + ham u y := by
  rw [ham_cons]; split <;> omega

/-- **The extension.** From any subsequence v of y and any sign c, fill each deleted position of y
with the last kept letter before it (c before the first kept letter). The result u has the length
of y, differs from y at most at the deleted positions, and c :: u has no more runs than c :: v. -/
theorem extend {v y : Word} (h : v.Sublist y) : ∀ c : Bool,
    ∃ u : Word, u.length = y.length ∧ ham u y + v.length ≤ y.length ∧ runs (c :: u) ≤ runs (c :: v) := by
  induction h with
  | slnil => intro c; exact ⟨[], rfl, Nat.le_refl 0, Nat.le_refl _⟩
  | @cons v y a _ ih =>
    intro c
    obtain ⟨u, hl, hd, hr⟩ := ih c
    refine ⟨c :: u, by simp [hl], ?_, ?_⟩
    · have := ham_cons_le c a u y
      simp only [List.length_cons]; omega
    · rw [runs_cc]; exact hr
  | @cons₂ v y a _ ih =>
    intro c
    obtain ⟨u, hl, hd, hr⟩ := ih a
    refine ⟨a :: u, by simp [hl], ?_, ?_⟩
    · rw [ham_cons, if_pos rfl]; simp only [List.length_cons]; omega
    · rw [runs_ca, runs_ca c a v]; omega

/-- The extension of a nonempty subsequence: no more runs than v itself. -/
theorem extend_runs {v y : Word} (h : v.Sublist y) (hv : v ≠ []) :
    ∃ u : Word, u.length = y.length ∧ ham u y + v.length ≤ y.length ∧ runs u ≤ runs v := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c v =>
    obtain ⟨u, hl, hd, hr⟩ := extend h c
    refine ⟨u, hl, hd, ?_⟩
    rw [runs_cc] at hr
    exact Nat.le_trans (runs_mono ((List.Sublist.refl u).cons c)) hr

/-- **The empty-subsequence case.** Deleting every letter leaves the empty word, with 0 runs, but
every word u of the same length has at least one run when y ≠ []; the extension still gives a word
u within Hamming distance |y| of y with at most one run (a constant word). -/
theorem extend_empty (y : Word) :
    ∃ u : Word, u.length = y.length ∧ ham u y ≤ y.length ∧ runs u ≤ 1 := by
  obtain ⟨u, hl, hd, hr⟩ := extend (List.nil_sublist y) false
  refine ⟨u, hl, by simp at hd; omega, ?_⟩
  have h1 : runs [false] = 1 := rfl
  exact Nat.le_trans (runs_mono ((List.Sublist.refl u).cons false)) (h1 ▸ hr)

/-- **The Hamming ball gives Robust**, when t ≠ 1 or y has at least three letters. -/
theorem robust_of_ball (y : Word) (t : Nat) (ht : t ≠ 1 ∨ 3 ≤ y.length)
    (h : ∀ u : Word, u.length = y.length → ham u y ≤ 2 → t ≤ runs u) : Robust y t 2 := by
  intro v hv hl
  cases v with
  | nil =>
    -- the empty subsequence: then y has at most two letters
    obtain ⟨u, hu, hd, hr⟩ := extend_empty y
    have h1 := h u hu (by simp at hl; omega)
    simp at hl
    show t ≤ 0
    omega
  | cons c v =>
    obtain ⟨u, hu, hd, hr⟩ := extend_runs hv (List.cons_ne_nil c v)
    exact Nat.le_trans (h u hu (by omega)) hr

/-- **Both directions.** -/
theorem ball_iff_robust (y : Word) (t : Nat) (ht : t ≠ 1 ∨ 3 ≤ y.length) :
    (∀ u : Word, u.length = y.length → ham u y ≤ 2 → t ≤ runs u) ↔ Robust y t 2 :=
  ⟨robust_of_ball y t ht, ball_of_robust y t⟩

/-- **The side condition is needed.** For y = [false, false] and t = 1 every word of length two
has a run, but deleting both letters leaves none. -/
theorem empty_case_needed :
    (∀ u : Word, u.length = 2 → ham u [false, false] ≤ 2 → 1 ≤ runs u) ∧
      ¬ Robust [false, false] 1 2 := by
  refine ⟨?_, ?_⟩
  · intro u hu _
    cases u with
    | nil => simp at hu
    | cons a u => simp [runs]
  · intro h
    have := h [] (List.nil_sublist _) (by simp)
    simp [runs] at this

/-! ## 6. The translation -/

/-- **The translation, for r < n.** -/
theorem translation_gen (n r : Nat) (b : Bool) (z : Word) (hrn : r < n) (hz : z.length = n) :
    (∀ w : Word, w.length = n → ham w z ≤ 2 → runs w ≤ r) ↔
      Robust (wxor z (alt b n)) (n + 1 - r) 2 := by
  have hy : (wxor z (alt b n)).length = n := alt_xor_length b n z hz
  rw [← ball_iff_robust (wxor z (alt b n)) (n + 1 - r) (Or.inl (by omega)), hy]
  constructor
  · intro hw u hu hd
    have hwl := alt_xor_length b n u hu
    have hdist : ham (wxor u (alt b n)) z ≤ 2 := by
      rw [← alt_invol b n z hz, alt_ham b n u (wxor z (alt b n)) hu hy]; exact hd
    have h1 := hw _ hwl hdist
    have h2 := runs_alt b u (by intro e; rw [e] at hu; simp at hu; omega)
    rw [hu] at h2
    omega
  · intro hu w hw hd
    have hul := alt_xor_length b n w hw
    have hdist : ham (wxor w (alt b n)) (wxor z (alt b n)) ≤ 2 := by
      rw [alt_ham b n w z hw hz]; exact hd
    have h1 := hu _ hul hdist
    have h2 := runs_alt b w (by intro e; rw [e] at hw; simp at hw; omega)
    rw [hw] at h2
    omega

/-- **The translation (Lean 10).** For 5 ≤ r < n, a word z of length n and either alternating
word a = alt b n: every length-n word within Hamming distance two of z has at most r runs if and
only if Robust (z XOR a) (n + 1 − r) 2. -/
theorem translation (n r : Nat) (b : Bool) (z : Word) (_hr : 5 ≤ r) (hrn : r < n)
    (hz : z.length = n) :
    (∀ w : Word, w.length = n → ham w z ≤ 2 → runs w ≤ r) ↔
      Robust (wxor z (alt b n)) (n + 1 - r) 2 :=
  translation_gen n r b z hrn hz

/-- The same with the distance written ham z w. -/
theorem translation_comm (n r : Nat) (b : Bool) (z : Word) (hr : 5 ≤ r) (hrn : r < n)
    (hz : z.length = n) :
    (∀ w : Word, w.length = n → ham z w ≤ 2 → runs w ≤ r) ↔
      Robust (wxor z (alt b n)) (n + 1 - r) 2 := by
  rw [← translation n r b z hr hrn hz]
  constructor
  · intro h w hw hd; exact h w hw (by rw [ham_comm]; exact hd)
  · intro h w hw hd; exact h w hw (by rw [ham_comm]; exact hd)

/-! ## 7. Examples (by `decide`) -/

example : alt false 6 = [false, true, false, true, false, true] := by decide
example : alt true 6 = [true, false, true, false, true, false] := by decide
example : ham [true, true, false, false] [true, false, false, true] = 2 := by decide
example : wxor [true, true, true, false, false, false] (alt false 6) =
    [true, false, true, true, false, true] := by decide
example : runs [true, true, true, false, false, false] = 2 ∧
    runs (wxor [true, true, true, false, false, false] (alt false 6)) = 5 := by decide

end QuillBall

#print axioms QuillBall.ham_comm
#print axioms QuillBall.alt_not
#print axioms QuillBall.xor_invol
#print axioms QuillBall.ham_xor
#print axioms QuillBall.alt_invol
#print axioms QuillBall.alt_ham
#print axioms QuillBall.runs_alt
#print axioms QuillBall.ball_of_robust
#print axioms QuillBall.extend
#print axioms QuillBall.extend_runs
#print axioms QuillBall.extend_empty
#print axioms QuillBall.robust_of_ball
#print axioms QuillBall.ball_iff_robust
#print axioms QuillBall.empty_case_needed
#print axioms QuillBall.translation_gen
#print axioms QuillBall.translation
#print axioms QuillBall.translation_comm
