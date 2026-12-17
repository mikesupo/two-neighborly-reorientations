import QuillCircuits

/- S.A.I.L. independent manuscript checks. Lean 4.19.0, core only.
   The circuit description is input. Labels are numbered from zero. -/
open PaperII QuillCircle QuillUpper QuillLow QuillBall QuillPositions QuillCircuits
namespace QuillPaper
set_option autoImplicit false

/-- Manuscript Lemma 2 with no intermediate PosCond in the statement. -/
theorem circuit_runs (n r : Nat) (m : List Bool) (hm : m.length = n) :
    Neighborly n r 2 m ↔
      ∀ w : List Bool, w.length = n → ham w (m.map (fun b => !b)) ≤ 2 → runs w ≤ r :=
  (neighborly_iff_pos n r m hm).trans
    (pos_iff_ball n r (signWord m) (by simp [signWord, hm]))

/-- It suffices to start with + if *both* sign counts are retained. -/
theorem one_orientation (n r k : Nat) (m : List Bool) :
    Neighborly n r k m ↔ ∀ s : List Nat,
      (s.length = r+1 ∧ s.Pairwise (· < ·) ∧ ∀ i ∈ s, i < n) →
      k < posCount (reorient m (altSigned true s)) ∧
      k < negCount (reorient m (altSigned true s)) := by
  constructor
  · intro h s hs
    exact h _ ⟨s, true, hs, rfl⟩
  · intro h X hX
    obtain ⟨s, b, hs, rfl⟩ := hX
    cases b with
    | true => exact h s hs
    | false =>
      have he : altSigned false s = (altSigned true s).map (fun p => (p.1, !p.2)) :=
        altSigned_neg true s
      obtain ⟨hp, hn⟩ := pos_neg_swap m (altSigned true s)
      rw [he, hp, hn]
      exact (h s hs).symm

/-- B(x-y,j), including the negative-top convention of the manuscript. -/
def guarded (x y j : Nat) : Nat := if y ≤ x then choose (x-y) j else 0

theorem positive_index (x y j : Nat) (hj : 0 < j) :
    guarded x y j = choose (x-y) j := by
  unfold guarded
  split
  · rfl
  · exact (choose_lt _ _ (by omega)).symm

/-- Theorem 1 with precisely the variables and grouped terms of the paper. -/
theorem paper_formula (n r : Nat) (hr : 5 ≤ r) (hn : r < n) :
    let t := n + 1 - r
    let b := t + 2
    let u := n - b
    let U := sumBelow (choose (n-1)) (r-4)
    let L := guarded n (2*t) t + 2 * guarded n (2*t+1) (t-1)
    let M := choose u b + choose (u-1) (b-1) + n * choose u t
    countNeighborly n r 2 = 2 * (U + L + M) := by
  dsimp only
  rw [neighborly_expanded_r_range n r hr hn,
      positive_index n _ _ (by omega), positive_index n _ _ (by omega)]
  have hu : n - (n + 1 - r + 2) = r - 3 := by omega
  rw [hu, show n - 2 * (n + 1 - r) = 2*r-(n+2) by omega,
      show n - (2 * (n + 1 - r) + 1) = 2*r-(n+3) by omega,
      show n + 1 - r - 1 = n-r by omega,
      show n + 1 - r + 2 = n+3-r by omega,
      show n+3-r-1 = n+2-r by omega, show r-3-1 = r-4 by omega]

private theorem positive_choose (x j : Nat) (h : j ≤ x) : 0 < choose x j := by
  induction x generalizing j with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj, choose_zero]
    decide
  | succ x ih =>
    cases j with
    | zero => rw [choose_zero]; decide
    | succ j =>
      rw [choose_succ_succ]
      have := ih j (by omega)
      omega

/-- The large-n expression is exact if and only if n ≥ 2r-3.
    This concerns the count, not the deletion–contraction difference. -/
theorem exact_cutoff (n r : Nat) (hr : 5 ≤ r) (hn : r < n) :
    countNeighborly n r 2 = 2 * sumBelow (choose (n-1)) (r-4) ↔ 2*r-3 ≤ n := by
  rw [neighborly_expanded_r_range n r hr hn]
  constructor
  · intro he
    apply Classical.byContradiction
    intro h
    have hp : 0 < n * choose (r-3) (n+1-r) :=
      Nat.mul_pos (by omega) (positive_choose _ _ (by omega))
    omega
  · intro h
    rw [choose_lt (2*r-(n+2)) (n+1-r) (by omega),
        choose_lt (2*r-(n+3)) (n-r) (by omega),
        choose_lt (r-3) (n+3-r) (by omega),
        choose_lt (r-4) (n+2-r) (by omega),
        choose_lt (r-3) (n+1-r) (by omega)]
    simp

/-- Manuscript example on seven labels. Entries 4 and 5 in one-based notation
    are reversed. The two consecutive supports pass but omitting 5 fails. -/
private def negatives (s : List Nat) : Nat :=
  negCount (reorient [false,false,false,true,true,false,false] (altSigned true s))

theorem windows_miss :
    negatives [0,1,2,3,4,5] = 3 ∧ negatives [1,2,3,4,5,6] = 3 ∧
    negatives [0,1,2,3,5,6] = 2 := by decide +kernel

#print axioms windows_miss
#print axioms circuit_runs
#print axioms one_orientation
#print axioms positive_index
#print axioms paper_formula
#print axioms exact_cutoff
end QuillPaper
