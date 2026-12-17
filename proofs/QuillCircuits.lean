/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
From signed circuits to the count of 2-neighborly reorientations.
Input: on each increasing (r + 1)-support the two circuits have alternating
signs, with either initial sign. Here the ground set starts at zero. The
realization and oriented-matroid axioms are outside this formalization.
-/
import QuillPositions
open PaperII QuillCircle QuillCount QuillUpper QuillLow QuillMid QuillTotal QuillBall
  QuillBallCount QuillSubseq QuillPositions

namespace QuillCircuits

/-! ## 1. Reorientation subsets as membership masks -/

/-- Membership in R, read from the mask m: element e is in R iff m[e] = true. -/
def InR (m : List Bool) (e : Nat) : Bool := m.getD e false

/-- The elements of R, in increasing order. -/
def members (m : List Bool) : List Nat := (List.range m.length).filter (fun e => InR m e)

theorem mem_members (m : List Bool) (e : Nat) :
    e ∈ members m ↔ e < m.length ∧ InR m e = true := by
  simp [members, List.mem_filter, List.mem_range]

theorem members_sorted (m : List Bool) : (members m).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- The elements of R form a selection: increasing, below n. -/
theorem members_sel (m : List Bool) :
    Selection m.length (members m).length (members m) :=
  ⟨rfl, members_sorted m, fun e he => ((mem_members m e).mp he).1⟩

/-- The mask is recovered from the elements of R. -/
theorem mask_of_members (m : List Bool) :
    m = (List.range m.length).map (fun e => decide (e ∈ members m)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hm : (i ∈ members m) ↔ m[i] = true := by
      rw [mem_members]
      simp [InR, h1]
    simp only [List.getElem_map, List.getElem_range]
    cases hb : m[i] <;> simp_all

/-- **Different masks of one length give different subsets.** -/
theorem members_inj (m m' : List Bool) (hl : m.length = m'.length)
    (h : members m = members m') : m = m' := by
  rw [mask_of_members m, mask_of_members m', hl, h]

/-- Two increasing lists with the same elements are equal. -/
theorem eq_of_sorted_mem : ∀ (l₁ l₂ : List Nat), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp (by simp)) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have ha : a = b ∨ a ∈ t₂ := by simpa using (h a).mp (by simp)
    have hb : b = a ∨ b ∈ t₁ := by simpa using (h b).mpr (by simp)
    have hab : a = b := by
      rcases ha with ha | ha
      · exact ha
      · rcases hb with hb | hb
        · exact hb.symm
        · have := h₂.1 a ha; have := h₁.1 b hb; omega
    subst hab
    rw [eq_of_sorted_mem t₁ t₂ h₁.2 h₂.2 (fun x => ?_)]
    constructor
    · intro hx
      have hne : x ≠ a := by have := h₁.1 x hx; omega
      have := (h x).mp (by simp [hx])
      simp [hne] at this; exact this
    · intro hx
      have hne : x ≠ a := by have := h₂.1 x hx; omega
      have := (h x).mpr (by simp [hx])
      simp [hne] at this; exact this

/-- **Every subset is the set of members of a mask.** Any increasing list s of elements below n
is `members m` for the mask of length n that marks exactly the entries of s. -/
theorem members_surj (n : Nat) (s : List Nat) (hs : s.Pairwise (· < ·)) (hb : ∀ e ∈ s, e < n) :
    ∃ m : List Bool, m.length = n ∧ members m = s := by
  refine ⟨(List.range n).map (fun e => decide (e ∈ s)), by simp, ?_⟩
  apply eq_of_sorted_mem _ _ (members_sorted _) hs
  intro x
  rw [mem_members]
  constructor
  · rintro ⟨hx, hin⟩
    simp only [List.length_map, List.length_range] at hx
    simpa [InR, hx] using hin
  · intro hx
    have := hb x hx
    refine ⟨by simpa using this, ?_⟩
    simp [InR, this, hx]

/-- **The masks of length n enumerate the subsets of {0, ..., n − 1} exactly once.** Every mask
of length n is listed once in `allWords n`, and the mask ↦ subset map is injective and onto. -/
theorem masks_exactly_once (n : Nat) :
    (allWords n).Nodup ∧ (∀ m : List Bool, m ∈ allWords n ↔ m.length = n) ∧
    (∀ m ∈ allWords n, ∀ m' ∈ allWords n, members m = members m' → m = m') ∧
    (∀ s : List Nat, s.Pairwise (· < ·) → (∀ e ∈ s, e < n) →
      ∃ m ∈ allWords n, members m = s) := by
  refine ⟨nodup_allWords n, mem_allWords n, ?_, ?_⟩
  · intro m hm m' hm' h
    exact members_inj m m' (by rw [(mem_allWords n m).mp hm, (mem_allWords n m').mp hm']) h
  · intro s hs hb
    obtain ⟨m, hm, he⟩ := members_surj n s hs hb
    exact ⟨m, (mem_allWords n m).mpr hm, he⟩

/-- A subset and its complement are different masks (n ≥ 1): they are not identified. -/
theorem complement_distinct (m : List Bool) (h : 0 < m.length) : m.map (fun x => !x) ≠ m := by
  cases m with
  | nil => simp at h
  | cons a t => intro e; simp at e

/-! ## 2. Signed sets, the alternating circuits, reorientation -/

/-- A signed set: a list of pairs (element, sign), sign true for +, false for −. -/
abbrev Signed := List (Nat × Bool)

/-- The alternating signed set on the support s (listed in increasing order), first sign b:
the signs b, !b, b, ... along s. -/
def altSigned : Bool → List Nat → Signed
  | _, [] => []
  | b, e :: s => (e, b) :: altSigned (!b) s

/-- **The signed circuits of the alternating matroid C_r(n)** on {0, ..., n − 1}: on every
support of r + 1 elements, both alternating sign vectors. This is the explicit circuit
description used as input (see the header); the oriented-matroid axioms are not formalized. -/
def IsCircuit (n r : Nat) (X : Signed) : Prop :=
  ∃ s : List Nat, ∃ b : Bool, Selection n (r + 1) s ∧ X = altSigned b s

/-- Reorientation by R: the sign of every element of R is reversed. -/
def reorient (m : List Bool) (X : Signed) : Signed :=
  X.map (fun p => (p.1, p.2 != InR m p.1))

/-- |X⁺|, counted directly. -/
def posCount (X : Signed) : Nat := (X.filter (fun p => p.2)).length

/-- |X⁻|, counted directly and separately. -/
def negCount (X : Signed) : Nat := (X.filter (fun p => !p.2)).length

/-- **k-neighborly reorientation.** Every circuit X of C_r(n), reoriented by R, has more than k
positive and more than k negative elements. -/
def Neighborly (n r k : Nat) (m : List Bool) : Prop :=
  ∀ X : Signed, IsCircuit n r X → k < posCount (reorient m X) ∧ k < negCount (reorient m X)

open Classical in
/-- The number of k-neighborly reorientation subsets R of {0, ..., n − 1}, each subset counted
once by its mask; R and its complement are counted separately. -/
noncomputable def countNeighborly (n r k : Nat) : Nat :=
  ((allWords n).filter (fun m => decide (Neighborly n r k m))).length

theorem countNeighborly_cnt (n r k : Nat) :
    countNeighborly n r k = cnt (Neighborly n r k) (allWords n) := rfl

/-! ## 3. Both signs of a circuit -/

theorem altSigned_length (b : Bool) : ∀ s : List Nat, (altSigned b s).length = s.length
  | [] => rfl
  | _ :: s => by simp [altSigned, altSigned_length (!b) s]

/-- The second alternating circuit on a support is the negative of the first. -/
theorem altSigned_neg (b : Bool) : ∀ s : List Nat,
    altSigned (!b) s = (altSigned b s).map (fun p => (p.1, !p.2))
  | [] => rfl
  | e :: s => by
    have ih := altSigned_neg (!b) s
    rw [Bool.not_not] at ih
    simp [altSigned, ih]

/-- The circuits of C_r(n) are closed under negation. -/
theorem circuit_neg (n r : Nat) (X : Signed) (h : IsCircuit n r X) :
    IsCircuit n r (X.map (fun p => (p.1, !p.2))) := by
  obtain ⟨s, b, hs, rfl⟩ := h
  exact ⟨s, !b, hs, (altSigned_neg b s).symm⟩

theorem pos_neg_swap (m : List Bool) : ∀ X : Signed,
    posCount (reorient m (X.map (fun p => (p.1, !p.2)))) = negCount (reorient m X) ∧
    negCount (reorient m (X.map (fun p => (p.1, !p.2)))) = posCount (reorient m X)
  | [] => ⟨rfl, rfl⟩
  | p :: X => by
    obtain ⟨h1, h2⟩ := pos_neg_swap m X
    simp only [posCount, negCount, reorient, List.map_cons, List.filter_cons] at h1 h2 ⊢
    cases p.2 <;> cases InR m p.1 <;> simp_all

/-! ## 4. Counting signs is measuring Hamming distance -/

/-- The sign word of a mask: + (true) off R, − (false) on R. -/
def signWord (m : List Bool) : Word := m.map (fun x => !x)

theorem signWord_getD (m : List Bool) (e : Nat) (h : e < m.length) :
    (signWord m).getD e false = !(InR m e) := by
  simp [signWord, InR, h]

/-- **The key count.** On a support s inside the ground set, the negative elements of the
reoriented alternating circuit with first sign b are the places where the sign word, read on s,
differs from alt b; the positive ones are where it differs from alt (!b). -/
theorem signs_eq_ham (m : List Bool) : ∀ (b : Bool) (s : List Nat), (∀ e ∈ s, e < m.length) →
    negCount (reorient m (altSigned b s)) = ham (read (signWord m) s) (alt b s.length) ∧
    posCount (reorient m (altSigned b s)) = ham (read (signWord m) s) (alt (!b) s.length)
  | _, [], _ => ⟨rfl, rfl⟩
  | b, e :: s, hs => by
    obtain ⟨ih1, ih2⟩ := signs_eq_ham m (!b) s (fun x hx => hs x (by simp [hx]))
    rw [Bool.not_not] at ih2
    have he := signWord_getD m e (hs e (by simp))
    simp only [negCount, posCount, reorient, altSigned, List.map_cons, List.filter_cons,
      read_cons, he, List.length_cons, alt, ham_cons] at ih1 ih2 ⊢
    cases b <;> cases InR m e <;> simp_all <;> omega

/-! ## 5. The identification -/

/-- **k-neighborly, as a statement about sign words.** For a mask m of length n: R is
k-neighborly in C_r(n) iff every selection of r + 1 positions reads, off the sign word of m,
a word at Hamming distance more than k from both alternating words. -/
theorem neighborly_iff_ham (n r k : Nat) (m : List Bool) (hm : m.length = n) :
    Neighborly n r k m ↔ ∀ s : List Nat, Selection n (r + 1) s → ∀ b : Bool,
      k < ham (read (signWord m) s) (alt b (r + 1)) := by
  constructor
  · intro h s hs b
    have hb : ∀ e ∈ s, e < m.length := fun e he => hm ▸ hs.2.2 e he
    have := (h (altSigned b s) ⟨s, b, hs, rfl⟩).2
    rw [(signs_eq_ham m b s hb).1, hs.1] at this
    exact this
  · rintro h X ⟨s, b, hs, rfl⟩
    have hb : ∀ e ∈ s, e < m.length := fun e he => hm ▸ hs.2.2 e he
    obtain ⟨h1, h2⟩ := signs_eq_ham m b s hb
    rw [h1, h2, hs.1]
    exact ⟨h s hs (!b), h s hs b⟩

/-- **The signed-circuit identification (k = 2).** For a mask m of length n, R is 2-neighborly
in C_r(n) iff the sign word of m (positive off R) satisfies Lean 13's PosCond n r. -/
theorem neighborly_iff_pos (n r : Nat) (m : List Bool) (hm : m.length = n) :
    Neighborly n r 2 m ↔ PosCond n r (signWord m) := by
  rw [neighborly_iff_ham n r 2 m hm]
  exact Iff.rfl

/-! ## 6. Complements -/

theorem reorient_compl (m : List Bool) : ∀ X : Signed, (∀ p ∈ X, p.1 < m.length) →
    posCount (reorient (m.map (fun x => !x)) X) = negCount (reorient m X) ∧
    negCount (reorient (m.map (fun x => !x)) X) = posCount (reorient m X)
  | [], _ => ⟨rfl, rfl⟩
  | p :: X, hX => by
    obtain ⟨h1, h2⟩ := reorient_compl m X (fun q hq => hX q (by simp [hq]))
    have hp : InR (m.map (fun x => !x)) p.1 = !(InR m p.1) := by
      have := hX p (by simp)
      simp [InR, this]
    simp only [posCount, negCount, reorient, List.map_cons, List.filter_cons, hp] at h1 h2 ⊢
    cases p.2 <;> cases InR m p.1 <;> simp_all

/-- R is k-neighborly iff its complement is. Both are counted (section 1). -/
theorem complement_neighborly (n r k : Nat) (m : List Bool) (hm : m.length = n) :
    Neighborly n r k m ↔ Neighborly n r k (m.map (fun x => !x)) := by
  have key : ∀ X, IsCircuit n r X → ∀ p ∈ X, p.1 < m.length := by
    rintro X ⟨s, b, hs, rfl⟩ p hp
    rw [hm]
    have : ∀ (b : Bool) (s : List Nat), ∀ p ∈ altSigned b s, p.1 ∈ s := by
      intro b s
      induction s generalizing b with
      | nil => simp [altSigned]
      | cons e s ih =>
        intro p hp
        simp only [altSigned, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp
        · exact List.mem_cons_of_mem _ (ih (!b) p hp)
    exact hs.2.2 _ (this b s p hp)
  constructor
  · intro h X hX
    obtain ⟨h1, h2⟩ := reorient_compl m X (key X hX)
    rw [h1, h2]; exact (h X hX).symm
  · intro h X hX
    obtain ⟨h1, h2⟩ := reorient_compl m X (key X hX)
    have := h X hX
    rw [h1, h2] at this; exact this.symm

/-! ## 7. The count -/

/-- Complementing every word is a bijection of the words of length n onto themselves. -/
theorem not_perm_count (n : Nat) (P : Word → Prop) :
    cnt (fun m => P (signWord m)) (allWords n) = cnt P (allWords n) := by
  have back : ∀ z : Word, signWord (signWord z) = z := by
    intro z
    induction z with
    | nil => rfl
    | cons a t ih =>
      simp only [signWord, List.map_cons] at ih ⊢
      rw [ih, Bool.not_not]
  have maps : ∀ z ∈ allWords n, signWord z ∈ allWords n := by
    intro z hz
    rw [mem_allWords] at hz ⊢
    simp [signWord, hz]
  rw [← cnt_map P signWord (allWords n)]
  unfold cnt
  apply same_length
  · apply List.Nodup.sublist List.filter_sublist
    apply nodup_map_on _ _ _ (nodup_allWords n)
    intro x _ y _ e
    rw [← back x, ← back y, e]
  · exact List.Nodup.sublist List.filter_sublist (nodup_allWords n)
  · intro x
    simp only [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      exact ⟨maps z hz, hp⟩
    · rintro ⟨hx, hp⟩
      exact ⟨⟨signWord x, maps x hx, back x⟩, hp⟩

/-- **The count transfers.** The number of 2-neighborly reorientation subsets of C_r(n) equals
Lean 13's countPos n r, for all n and r. -/
theorem count_transfer (n r : Nat) : countNeighborly n r 2 = countPos n r := by
  rw [countNeighborly_cnt, countPos_cnt, ← not_perm_count n (PosCond n r)]
  exact cnt_congr _ _ _ (fun m hm => neighborly_iff_pos n r m ((mem_allWords n m).mp hm))

/-- **The exact count of 2-neighborly reorientations of C_r(n)**, for 5 ≤ r < n. -/
theorem neighborly_expanded_r (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countNeighborly n r 2 = 2 * (
      sumBelow (fun i => if i + 5 ≤ r then choose (n - 1) i else 0) n
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [count_transfer]; exact pos_expanded_r n r h5 hrn

/-- The same, with the first sum by its range i = 0, ..., r − 5. -/
theorem neighborly_expanded_r_range (n r : Nat) (h5 : 5 ≤ r) (hrn : r < n) :
    countNeighborly n r 2 = 2 * (
      sumBelow (choose (n - 1)) (r - 4)
      + (choose (2 * r - (n + 2)) (n + 1 - r) + 2 * choose (2 * r - (n + 3)) (n - r))
      + (choose (r - 3) (n + 3 - r) + choose (r - 4) (n + 2 - r)
          + n * choose (r - 3) (n + 1 - r))) := by
  rw [count_transfer]; exact pos_expanded_r_range n r h5 hrn

/-- In Lean 11's form, with t = n + 1 − r. -/
theorem neighborly_count (n r t : Nat) (h5 : 5 ≤ r) (hrn : r < n) (ht : t = n + 1 - r) :
    countNeighborly n r 2 = 2 * (upperSum n t + lowFormula n t + midFormula n t) := by
  rw [count_transfer]; exact pos_count n r t h5 hrn ht

/-- Rank 5 on 6 elements: 20 reorientation subsets (from the formula). -/
theorem neighborly_6_5 : countNeighborly 6 5 2 = 20 := by
  rw [neighborly_expanded_r_range 6 5 (by decide) (by decide)]; decide

/-- Rank 11 on 15 elements: 14,668 reorientation subsets. -/
theorem neighborly_15_11 : countNeighborly 15 11 2 = 14668 := by
  rw [count_transfer]; exact pos_worked_15_11

/-! ## 8. A direct computation from the circuits, with no use of the Quill counts -/

/-- The test of `Neighborly` as a Boolean function, over the listing `sels` of supports. -/
def neighborlyB (n r k : Nat) (m : List Bool) : Bool :=
  (sels n (r + 1)).all (fun s => [false, true].all (fun b =>
    decide (k < posCount (reorient m (altSigned b s))) &&
    decide (k < negCount (reorient m (altSigned b s)))))

theorem neighborly_iff_B (n r k : Nat) (m : List Bool) :
    Neighborly n r k m ↔ neighborlyB n r k m = true := by
  unfold neighborlyB Neighborly
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h s hs b _
    exact h _ ⟨s, b, (mem_sels n (r + 1) s).mp hs, rfl⟩
  · rintro h X ⟨s, b, hs, rfl⟩
    exact h s ((mem_sels n (r + 1) s).mpr hs) b (by cases b <;> simp)

/-- The count equals a computable count straight from the circuits. -/
theorem countNeighborly_B (n r k : Nat) :
    countNeighborly n r k = ((allWords n).filter (neighborlyB n r k)).length := by
  unfold countNeighborly
  congr 1
  apply List.filter_congr
  intro m _
  cases hb : neighborlyB n r k m <;> simp [neighborly_iff_B, hb]

/-- Rank 5 on 6 elements, computed from the circuits alone: 20. -/
theorem direct_6_5 : countNeighborly 6 5 2 = 20 := by
  rw [countNeighborly_B]; decide +kernel

/-- Rank 6 on 8 elements, computed from the circuits alone: 32. -/
theorem direct_8_6 : countNeighborly 8 6 2 = 32 := by
  rw [countNeighborly_B]; decide +kernel

/-- Rank 7 on 9 elements, computed from the circuits alone: 152. -/
theorem direct_9_7 : countNeighborly 9 7 2 = 152 := by
  rw [countNeighborly_B]; decide +kernel

/-- Rank 7 on 10 elements, computed from the circuits alone: 112. -/
theorem direct_10_7 : countNeighborly 10 7 2 = 112 := by
  rw [countNeighborly_B]; decide +kernel

/-- Rank 8 on 10 elements, computed from the circuits alone: 484. -/
theorem direct_10_8 : countNeighborly 10 8 2 = 484 := by
  rw [countNeighborly_B]; decide +kernel

/-! ## 9. Conventions on small examples -/

/-- Element 2 is in R = {0, 2}; element 1 is not. -/
example : InR [true, false, true] 2 = true ∧ InR [true, false, true] 1 = false := by decide
example : members [true, false, true] = [0, 2] := by decide
/-- The sign word is + off R and − on R. -/
example : signWord [true, false, true] = [false, true, false] := by decide
/-- The two circuits on the support {0, 2, 3}: + − + and − + −. -/
example : altSigned true [0, 2, 3] = [(0, true), (2, false), (3, true)] := by decide
example : altSigned false [0, 2, 3] = [(0, false), (2, true), (3, false)] := by decide
/-- Reorienting + − + by R = {2} gives + + +: three positive, no negative elements. -/
example : reorient [false, false, true, false] (altSigned true [0, 2, 3]) =
    [(0, true), (2, true), (3, true)] := by decide

end QuillCircuits

#print axioms QuillCircuits.mem_members
#print axioms QuillCircuits.members_sorted
#print axioms QuillCircuits.members_sel
#print axioms QuillCircuits.mask_of_members
#print axioms QuillCircuits.members_inj
#print axioms QuillCircuits.eq_of_sorted_mem
#print axioms QuillCircuits.members_surj
#print axioms QuillCircuits.masks_exactly_once
#print axioms QuillCircuits.complement_distinct
#print axioms QuillCircuits.altSigned_length
#print axioms QuillCircuits.altSigned_neg
#print axioms QuillCircuits.circuit_neg
#print axioms QuillCircuits.pos_neg_swap
#print axioms QuillCircuits.signWord_getD
#print axioms QuillCircuits.signs_eq_ham
#print axioms QuillCircuits.neighborly_iff_ham
#print axioms QuillCircuits.neighborly_iff_pos
#print axioms QuillCircuits.reorient_compl
#print axioms QuillCircuits.complement_neighborly
#print axioms QuillCircuits.not_perm_count
#print axioms QuillCircuits.count_transfer
#print axioms QuillCircuits.neighborly_expanded_r
#print axioms QuillCircuits.neighborly_expanded_r_range
#print axioms QuillCircuits.neighborly_count
#print axioms QuillCircuits.neighborly_6_5
#print axioms QuillCircuits.neighborly_15_11
#print axioms QuillCircuits.neighborly_iff_B
#print axioms QuillCircuits.countNeighborly_B
#print axioms QuillCircuits.direct_6_5
#print axioms QuillCircuits.direct_8_6
#print axioms QuillCircuits.direct_9_7
#print axioms QuillCircuits.direct_10_7
#print axioms QuillCircuits.direct_10_8
