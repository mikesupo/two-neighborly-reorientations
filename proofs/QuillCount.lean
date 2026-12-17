/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Counting labeled sign words by initial sign and gap set.
-/
import QuillMarks
open PaperII QuillCircle QuillGaps QuillMarks

namespace QuillCount

/-! ## 1. The two sides -/

/-- A labelled gap list allowed by Lean 04 (parity) and passing the test of Lean 03. -/
def Good (t : Nat) (G : List Bool) : Prop :=
  chosen G % 2 = t % 2 ∧
    (t + 4 ≤ chosen G ∨ (chosen G = t ∧ ¬ Close G) ∨ (chosen G = t + 2 ∧ ¬ TwoPairs G))

/-- A word to its first sign and its labelled gaps. -/
def toPair (t : Nat) (w : Word) : Bool × List Bool := (w.headD false, marks (odd t) w)

/-- A first sign and a gap list to a word: start with the sign, change it at each marked ordinary
gap. The closing entry is not read; for a good gap list it is forced (Lean 04). -/
def toWord (p : Bool × List Bool) : Word := p.1 :: follow p.1 p.2.dropLast

theorem marks_length (p : Bool) (w : Word) : (marks p w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a r =>
    show (gaps (a :: r) ++ [closing p (a :: r)]).length = _
    rw [List.length_append, gaps_length]
    simp

/-! ## 2. The bijection -/

theorem toWord_toPair (t : Nat) (w : Word) (hw : w ≠ []) : toWord (toPair t w) = w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a r =>
    simp only [toWord, toPair, List.headD_cons, marks, List.dropLast_concat]
    congr 1
    exact gaps_inj a _ _ (gaps_follow a _)

theorem toPair_toWord (t : Nat) (a : Bool) (G : List Bool) (hG : G ≠ [])
    (hp : chosen G % 2 = t % 2) : toPair t (toWord (a, G)) = (a, G) := by
  obtain ⟨w, hh, hw⟩ := exists_head t G hG hp a
  have hne : w ≠ [] := by intro e; rw [e] at hh; simp at hh
  have e1 : toPair t w = (a, G) := by
    cases w with
    | nil => exact absurd rfl hne
    | cons b r =>
      simp at hh
      subst hh
      simp [toPair, hw]
  have e2 := toWord_toPair t w hne
  rw [e1] at e2
  rw [e2, e1]

theorem good_of_robust (t : Nat) (ht : 2 ≤ t) (w : Word) (hw : w ≠ []) (h : Robust w t 2) :
    Good t (marks (odd t) w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a r => exact ⟨marks_parity a r t, (radius_two_gaps (a :: r) t ht).mp h⟩

theorem robust_of_good (t : Nat) (ht : 2 ≤ t) (w : Word) (h : Good t (marks (odd t) w)) :
    Robust w t 2 :=
  (radius_two_gaps w t ht).mpr h.2

/-- **The bijection.** For `n ≥ 1` and `t ≥ 2`, `toPair` and `toWord` are inverse maps between the
robust words of length `n` and the pairs of a first sign and a good gap list of length `n`. -/
theorem bijection (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    (∀ w : Word, w.length = n → Robust w t 2 →
        (toPair t w).2.length = n ∧ Good t (toPair t w).2) ∧
    (∀ (a : Bool) (G : List Bool), G.length = n → Good t G →
        (toWord (a, G)).length = n ∧ Robust (toWord (a, G)) t 2) ∧
    (∀ w : Word, w.length = n → Robust w t 2 → toWord (toPair t w) = w) ∧
    (∀ (a : Bool) (G : List Bool), G.length = n → Good t G → toPair t (toWord (a, G)) = (a, G)) := by
  have ne_of_len : ∀ {α : Type} (l : List α), l.length = n → l ≠ [] := by
    intro α l hl e; rw [e] at hl; simp at hl; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hl hr
    exact ⟨by simp [toPair, marks_length, hl], good_of_robust t ht w (ne_of_len w hl) hr⟩
  · intro a G hl hg
    have e := toPair_toWord t a G (ne_of_len G hl) hg.1
    have hm : marks (odd t) (toWord (a, G)) = G := congrArg Prod.snd e
    refine ⟨?_, robust_of_good t ht _ (by rw [hm]; exact hg)⟩
    rw [← marks_length (odd t), hm, hl]
  · intro w hl _
    exact toWord_toPair t w (ne_of_len w hl)
  · intro a G hl hg
    exact toPair_toWord t a G (ne_of_len G hl) hg.1

/-! ## 3. Finite sets as lists without repeats -/

/-- Every binary list of length `n`, each once. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allWords m).map (List.cons false) ++ (allWords m).map (List.cons true)

theorem mem_allWords : ∀ (n : Nat) (w : List Bool), w ∈ allWords n ↔ w.length = n
  | 0, w => by cases w <;> simp [allWords]
  | m + 1, w => by
    cases w with
    | nil => simp [allWords]
    | cons a r =>
      simp only [allWords, List.mem_append, List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro (⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩) <;> simp [(mem_allWords m v).mp hv]
      · intro h
        have hr : r ∈ allWords m := (mem_allWords m r).mpr (by omega)
        cases a
        · exact Or.inl ⟨r, hr, rfl, rfl⟩
        · exact Or.inr ⟨r, hr, rfl, rfl⟩

theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (L : List α),
    (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → L.Nodup → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: L, hf, hn => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at hn
    refine ⟨?_, nodup_map_on f L (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy])) hn.2⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    have := hf y (by simp [hy]) a (by simp) he
    rw [this] at hy
    exact hn.1 hy

theorem nodup_allWords : ∀ n : Nat, (allWords n).Nodup
  | 0 => by simp [allWords]
  | m + 1 => by
    have h := nodup_allWords m
    have h0 := nodup_map_on (List.cons false) (allWords m) (fun x _ y _ e => by simpa using e) h
    have h1 := nodup_map_on (List.cons true) (allWords m) (fun x _ y _ e => by simpa using e) h
    simp only [allWords, List.Nodup]
    rw [List.pairwise_append]
    refine ⟨h0, h1, ?_⟩
    intro x hx y hy e
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    simp at e

/-- Two lists without repeats and with the same members have the same length. -/
theorem same_length : ∀ (L M : List (List Bool)), L.Nodup → M.Nodup →
    (∀ x, x ∈ L ↔ x ∈ M) → L.length = M.length
  | [], M, _, _, h => by
    cases M with
    | nil => rfl
    | cons b M => exact absurd ((h b).mpr (by simp)) (by simp)
  | a :: L, M, hL, hM, h => by
    rw [List.nodup_cons] at hL
    have ha : a ∈ M := (h a).mp (by simp)
    have ih := same_length L (M.erase a) hL.2 (hM.erase a) (by
      intro x
      rw [hM.mem_erase_iff]
      constructor
      · intro hx
        exact ⟨fun e => hL.1 (e ▸ hx), (h x).mp (by simp [hx])⟩
      · rintro ⟨hne, hx⟩
        have := (h x).mpr hx
        simp at this
        rcases this with e | e
        · exact absurd e hne
        · exact e)
    rw [List.length_erase_of_mem ha] at ih
    have : 0 < M.length := by
      cases M with
      | nil => simp at ha
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

/-! ## 4. The counts -/

open Classical in
/-- The number of robust words of length `n`: Robust w t 2 over all binary words of length `n`. -/
noncomputable def countRobust (n t : Nat) : Nat :=
  ((allWords n).filter (fun w => decide (Robust w t 2))).length

open Classical in
/-- The number of good labelled gap lists of length `n`. -/
noncomputable def countGood (n t : Nat) : Nat :=
  ((allWords n).filter (fun G => decide (Good t G))).length

open Classical in
/-- The number of pairs (first sign, good gap list of length `n`). -/
noncomputable def countPairs (n t : Nat) : Nat :=
  (([false, true].flatMap (fun a => (allWords n).map (fun G => (a, G)))).filter
    (fun p => decide (Good t p.2))).length

open Classical in
/-- What `countRobust` counts: the list it measures holds exactly the robust words of length `n`,
each once. -/
theorem robust_list (n t : Nat) :
    (∀ w, w ∈ (allWords n).filter (fun w => decide (Robust w t 2)) ↔ w.length = n ∧ Robust w t 2) ∧
      ((allWords n).filter (fun w => decide (Robust w t 2))).Nodup := by
  refine ⟨fun w => ?_, List.Pairwise.filter _ (nodup_allWords n)⟩
  simp only [List.mem_filter, decide_eq_true_eq, mem_allWords]

open Classical in
/-- What `countGood` counts: the list it measures holds exactly the good gap lists of length `n`,
each once. -/
theorem good_list (n t : Nat) :
    (∀ G, G ∈ (allWords n).filter (fun G => decide (Good t G)) ↔ G.length = n ∧ Good t G) ∧
      ((allWords n).filter (fun G => decide (Good t G))).Nodup := by
  refine ⟨fun G => ?_, List.Pairwise.filter _ (nodup_allWords n)⟩
  simp only [List.mem_filter, decide_eq_true_eq, mem_allWords]

open Classical in
/-- The robust words with a given first sign, counted against the good gap lists. -/
theorem count_first (m t : Nat) (ht : 2 ≤ t) (a : Bool) :
    (((allWords m).map (List.cons a)).filter (fun w => decide (Robust w t 2))).length =
      countGood (m + 1) t := by
  let L := ((allWords m).map (List.cons a)).filter (fun w => decide (Robust w t 2))
  have hLn : L.Nodup :=
    List.Pairwise.filter _ (nodup_map_on (List.cons a) (allWords m)
      (fun x _ y _ e => by simpa using e) (nodup_allWords m))
  have memL : ∀ w, w ∈ L ↔ ∃ v, v.length = m ∧ w = a :: v ∧ Robust w t 2 := by
    intro w
    simp only [L, List.mem_filter, List.mem_map, decide_eq_true_eq, mem_allWords]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hr⟩; exact ⟨v, hv, rfl, hr⟩
    · rintro ⟨v, hv, rfl, hr⟩; exact ⟨⟨v, hv, rfl⟩, hr⟩
  have hinj : ∀ x ∈ L, ∀ y ∈ L, marks (odd t) x = marks (odd t) y → x = y := by
    intro x hx y hy e
    obtain ⟨u, _, rfl, _⟩ := (memL x).mp hx
    obtain ⟨v, _, rfl, _⟩ := (memL y).mp hy
    exact unique_head (odd t) _ _ e rfl
  have hmem : ∀ G, G ∈ L.map (marks (odd t)) ↔
      G ∈ (allWords (m + 1)).filter (fun G => decide (Good t G)) := by
    intro G
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, mem_allWords]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl, hr⟩ := (memL w).mp hw
      exact ⟨by rw [marks_length]; simp [hv], good_of_robust t ht _ (by simp) hr⟩
    · rintro ⟨hl, hg⟩
      have hG : G ≠ [] := by intro e; rw [e] at hl; simp at hl
      obtain ⟨w, hh, hw⟩ := exists_head t G hG hg.1 a
      cases w with
      | nil => simp at hh
      | cons b v =>
        simp at hh
        subst hh
        have hv : v.length = m := by
          have := marks_length (odd t) (b :: v)
          rw [hw, hl] at this
          simp at this
          omega
        exact ⟨b :: v, (memL _).mpr ⟨v, hv, rfl, robust_of_good t ht _ (by rw [hw]; exact hg)⟩, hw⟩
  have := same_length (L.map (marks (odd t))) _ (nodup_map_on _ L hinj hLn)
    (List.Pairwise.filter _ (nodup_allWords (m + 1))) hmem
  rw [List.length_map] at this
  exact this

/-- **The cardinality identity.** For `n ≥ 1` and `t ≥ 2` the number of robust words of length `n`
is twice the number of good labelled gap lists of length `n`. -/
theorem card_identity (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countRobust n t = 2 * countGood n t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold countRobust
  simp only [allWords, List.filter_append, List.length_append]
  rw [count_first m t ht false, count_first m t ht true]
  omega

open Classical in
/-- **The pairs side.** The pairs (first sign, good gap list of length `n`) number twice the good
gap lists, so `card_identity` equates the sizes of the two sides of the bijection. -/
theorem card_pairs (n t : Nat) : countPairs n t = 2 * countGood n t := by
  unfold countPairs countGood
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
    List.length_append, List.filter_map, List.length_map]
  have : ∀ a : Bool, ((allWords n).filter ((fun p : Bool × List Bool => decide (Good t p.2)) ∘
      (fun G => (a, G)))).length = ((allWords n).filter (fun G => decide (Good t G))).length := by
    intro a; rfl
  rw [this false, this true]
  omega

theorem card_robust_pairs (n t : Nat) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    countRobust n t = countPairs n t := by
  rw [card_identity n t hn ht, card_pairs]

end QuillCount

#print axioms QuillCount.toWord_toPair
#print axioms QuillCount.toPair_toWord
#print axioms QuillCount.bijection
#print axioms QuillCount.mem_allWords
#print axioms QuillCount.nodup_allWords
#print axioms QuillCount.same_length
#print axioms QuillCount.robust_list
#print axioms QuillCount.good_list
#print axioms QuillCount.count_first
#print axioms QuillCount.card_identity
#print axioms QuillCount.card_pairs
#print axioms QuillCount.card_robust_pairs
