/-
S.A.I.L. | Michael S. Moniz | Counting 2-neighborly reorientations
Lean 4.19.0 | Apache-2.0 | Proof development assisted by Claude (Anthropic).
Expressing the deletion criterion using marked gaps.
-/
import QuillTwo
open PaperII QuillCircle QuillCost QuillTwo

namespace QuillGaps

/-! ## 1. Rotations -/

/-- `M` is `L` read round the circle from another starting point. -/
def Rot (L M : List Bool) : Prop := ∃ U V : List Bool, L = U ++ V ∧ M = V ++ U

theorem rot_refl (L : List Bool) : Rot L L := ⟨L, [], by simp, by simp⟩

theorem rot_symm {L M : List Bool} (h : Rot L M) : Rot M L := by
  obtain ⟨U, V, rfl, rfl⟩ := h
  exact ⟨V, U, rfl, rfl⟩

theorem rot_trans {L M N : List Bool} (h1 : Rot L M) (h2 : Rot M N) : Rot L N := by
  obtain ⟨U, V, rfl, rfl⟩ := h1
  obtain ⟨U', V', e, rfl⟩ := h2
  rcases List.append_eq_append_iff.mp e with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · exact ⟨a', V' ++ V, by simp, by simp⟩
  · exact ⟨U ++ U', c', by simp, by simp⟩

/-- Move the last entry to the front. -/
theorem rot_last (A : List Bool) (b : Bool) : Rot (A ++ [b]) (b :: A) := ⟨A, [b], rfl, rfl⟩

/-- A rotation that begins with a mark can be cut just before that mark. -/
theorem rot_start {L M : List Bool} (h : Rot L M) (hm : ∃ R, M = true :: R) :
    ∃ U V R, L = U ++ V ∧ V = true :: R ∧ M = V ++ U := by
  obtain ⟨U, V, rfl, rfl⟩ := h
  obtain ⟨R, hR⟩ := hm
  cases V with
  | nil => exact ⟨[], U, R, by simp, by simpa using hR, by simp⟩
  | cons b V =>
    simp at hR
    obtain ⟨rfl, _⟩ := hR
    exact ⟨U, true :: V, V, rfl, rfl, rfl⟩

/-! ## 2. The two conditions on marked gaps -/

/-- Two marked gaps one or two places apart round the circle. -/
def Close (L : List Bool) : Prop :=
  ∃ M, Rot L M ∧ ((∃ R, M = true :: true :: R) ∨ (∃ R, M = true :: false :: true :: R))

/-- Two disjoint pairs of neighbouring marked gaps round the circle. -/
def TwoPairs (L : List Bool) : Prop :=
  ∃ M, Rot L M ∧ ∃ R1 R2, M = true :: true :: (R1 ++ true :: true :: R2)

theorem close_rot {L M : List Bool} (h : Rot L M) (hc : Close L) : Close M := by
  obtain ⟨N, hN, hp⟩ := hc
  exact ⟨N, rot_trans (rot_symm h) hN, hp⟩

theorem pairs_rot {L M : List Bool} (h : Rot L M) (hc : TwoPairs L) : TwoPairs M := by
  obtain ⟨N, hN, hp⟩ := hc
  exact ⟨N, rot_trans (rot_symm h) hN, hp⟩

/-! ## 3. Stretches written out as gaps -/

/-- Each stretch of `x` signs becomes `x − 1` unmarked gaps and then one marked gap. -/
def blocks : List Nat → List Bool
  | [] => []
  | y :: ys => List.replicate (y - 1) false ++ true :: blocks ys

theorem blocks_append : ∀ (P Q : List Nat), blocks (P ++ Q) = blocks P ++ blocks Q
  | [], _ => rfl
  | y :: P, Q => by simp [blocks, blocks_append P Q]

theorem chosen_blocks : ∀ ys : List Nat, chosen (blocks ys) = ys.length
  | [] => rfl
  | y :: ys => by
    simp only [blocks, chosen_append, chosen_none, chosen, chosen_blocks ys, List.length_cons]
    simp; omega

theorem blocks_last : ∀ ys : List Nat, ys ≠ [] → ∃ X, blocks ys = X ++ [true]
  | [], h => absurd rfl h
  | [y], _ => ⟨List.replicate (y - 1) false, by simp [blocks]⟩
  | y :: z :: ys, _ => by
    obtain ⟨X, hX⟩ := blocks_last (z :: ys) (by simp)
    exact ⟨List.replicate (y - 1) false ++ true :: X, by rw [blocks, hX]; simp⟩

theorem rot_blocks (P Q : List Nat) : Rot (blocks (P ++ Q)) (blocks (Q ++ P)) :=
  ⟨blocks P, blocks Q, blocks_append P Q, blocks_append Q P⟩

theorem not_true_rep {k : Nat} {U V : List Bool} (h : List.replicate k false = U ++ true :: V) : False := by
  have : true ∈ List.replicate k false := by rw [h]; simp
  exact absurd (List.eq_of_mem_replicate this) (by decide)

/-- Cutting the gaps of `blocks ys` just before a marked gap cuts the stretches. -/
theorem split_true : ∀ (ys : List Nat) (U V : List Bool), U ++ V = blocks ys → (∃ R, V = true :: R) →
    ∃ ys1 y ys2, ys = ys1 ++ y :: ys2 ∧ U = blocks ys1 ++ List.replicate (y - 1) false ∧
      V = true :: blocks ys2
  | [], U, V, h, ⟨R, hR⟩ => by subst hR; simp [blocks] at h
  | y0 :: ys, U, V, h, ⟨R, hR⟩ => by
    rw [blocks] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hU, hV⟩ | ⟨c', hU, hV⟩
    · cases a' with
      | nil =>
        simp at hU hV
        exact ⟨[], y0, ys, rfl, by simp [blocks, hU], hV⟩
      | cons b a' =>
        rw [hR] at hV
        simp at hV
        obtain ⟨rfl, _⟩ := hV
        exact (not_true_rep hU).elim
    · cases c' with
      | nil =>
        simp at hU hV
        exact ⟨[], y0, ys, rfl, by simp [blocks, hU], hV.symm⟩
      | cons b c' =>
        simp at hV
        obtain ⟨rfl, hV⟩ := hV
        obtain ⟨ys1, y, ys2, e, hU', hV'⟩ := split_true ys c' V hV.symm ⟨R, hR⟩
        refine ⟨y0 :: ys1, y, ys2, by rw [e]; rfl, ?_, hV'⟩
        rw [hU, hU']
        simp [blocks]

/-- A rotation of `blocks ys` that begins with a mark. -/
theorem rot_blocks_true (ys : List Nat) (M : List Bool) (h : Rot (blocks ys) M) (hm : ∃ R, M = true :: R) :
    ∃ ys1 y ys2, ys = ys1 ++ y :: ys2 ∧
      M = true :: (blocks (ys2 ++ ys1) ++ List.replicate (y - 1) false) := by
  obtain ⟨U, V, R, e, hV, hM⟩ := rot_start h hm
  obtain ⟨ys1, y, ys2, hy, hU, hV'⟩ := split_true ys U V e.symm ⟨R, hV⟩
  exact ⟨ys1, y, ys2, hy, by rw [hM, hV', hU, blocks_append]; simp⟩

/-! ## 4. Twins are unchanged by rotating the stretches -/

theorem twins_step (a : Nat) (l : List Nat) (h : Twins (a :: l)) : Twins (l ++ [a]) := by
  obtain ⟨L, M, R, e, hM, hLR⟩ := h
  cases L with
  | cons b L =>
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨L, M, R ++ [a], by simp, hM, Or.inr (by simp)⟩
  | nil =>
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    have hR : R ≠ [] := by
      rcases hLR with h | h
      · exact absurd rfl h
      · exact h
    exact ⟨M, R, [], by simp, hR, Or.inl hM⟩

theorem twins_rot : ∀ (P Q : List Nat), Twins (P ++ Q) → Twins (Q ++ P)
  | [], Q, h => by simpa using h
  | a :: P, Q, h => by
    have h1 := twins_step a (P ++ Q) h
    have h2 := twins_rot P (Q ++ [a]) (by simpa using h1)
    simpa using h2

/-! ## 5. The two conditions read on stretches -/

/-- Close marks are a stretch of at most two signs. -/
theorem close_blocks (ys : List Nat) (hl : 2 ≤ ys.length) :
    Close (blocks ys) ↔ ∃ y ∈ ys, y ≤ 2 := by
  constructor
  · rintro ⟨M, hM, hp⟩
    have hs : ∃ R, M = true :: R := by
      rcases hp with ⟨R, rfl⟩ | ⟨R, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨ys1, y, ys2, hy, e⟩ := rot_blocks_true ys M hM hs
    cases hz : ys2 ++ ys1 with
    | nil =>
      have e' : M = true :: List.replicate (y - 1) false := by rw [e, hz]; simp [blocks]
      rcases hp with ⟨R, rfl⟩ | ⟨R, rfl⟩
      · exact (not_true_rep (U := []) (List.cons.inj e').2.symm).elim
      · exact (not_true_rep (U := [false]) (List.cons.inj e').2.symm).elim
    | cons z zs =>
      have hzm : z ∈ ys := by
        have : z ∈ ys2 ++ ys1 := by rw [hz]; simp
        rw [hy]; simp at this ⊢
        rcases this with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      refine ⟨z, hzm, ?_⟩
      rw [hz, blocks] at e
      rcases hp with ⟨R, rfl⟩ | ⟨R, rfl⟩
      · simp at e
        cases h1 : z - 1 with
        | zero => omega
        | succ k => rw [h1] at e; simp [List.replicate_succ] at e
      · simp at e
        cases h1 : z - 1 with
        | zero => rw [h1] at e; simp at e
        | succ k =>
          cases k with
          | zero => omega
          | succ k => rw [h1] at e; simp [List.replicate_succ] at e
  · rintro ⟨y, hy, h2⟩
    obtain ⟨L, R, e⟩ := List.append_of_mem hy
    have hne : R ++ L ≠ [] := by
      intro h
      have : L = [] ∧ R = [] := by simpa [and_comm] using h
      rw [this.1, this.2] at e
      rw [e] at hl
      simp at hl
    obtain ⟨X, hX⟩ := blocks_last _ hne
    have r1 : Rot (blocks ys) (blocks ((y :: R) ++ L)) := by rw [e]; exact rot_blocks L (y :: R)
    have hb : blocks ((y :: R) ++ L) = (List.replicate (y - 1) false ++ true :: X) ++ [true] := by
      rw [List.cons_append, blocks, hX]; simp
    rw [hb] at r1
    refine ⟨_, rot_trans r1 (rot_last _ true), ?_⟩
    cases h1 : y - 1 with
    | zero => exact Or.inl ⟨X, by simp⟩
    | succ k =>
      cases k with
      | zero => exact Or.inr ⟨X, by simp⟩
      | succ k => omega

/-- Two neighbouring marked gaps inside `blocks zs`, followed by unmarked gaps, come from a stretch
of one sign that is not the first. -/
theorem pair_inside : ∀ (zs : List Nat) (k : Nat) (R1 R2 : List Bool), (∀ z ∈ zs, 0 < z) →
    blocks zs ++ List.replicate k false = R1 ++ true :: true :: R2 →
    ∃ A a B, zs = A ++ a :: 1 :: B
  | [], k, R1, R2, _, h => by
    simp [blocks] at h
    exact (not_true_rep h).elim
  | c :: cs, k, R1, R2, hp, h => by
    simp only [blocks, List.append_assoc, List.cons_append] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hR1, hrest⟩ | ⟨c', hR1, hrest⟩
    · cases a' with
      | nil =>
        simp at hrest
        -- blocks cs ++ replicate k false = true :: R2
        cases cs with
        | nil => simp [blocks] at hrest; exact (not_true_rep (U := []) hrest).elim
        | cons d ds =>
          have hd : 0 < d := hp d (by simp)
          simp [blocks] at hrest
          cases h1 : d - 1 with
          | zero =>
            have : d = 1 := by omega
            exact ⟨[], c, ds, by simp [this]⟩
          | succ j => rw [h1] at hrest; simp [List.replicate_succ] at hrest
      | cons b a' =>
        simp at hrest
        obtain ⟨rfl, hrest⟩ := hrest
        obtain ⟨A, a, B, e⟩ := pair_inside cs k a' R2 (fun z hz => hp z (by simp [hz])) hrest
        exact ⟨c :: A, a, B, by rw [e]; rfl⟩
    · cases c' with
      | nil =>
        simp at hrest
        cases cs with
        | nil => simp [blocks] at hrest; exact (not_true_rep (U := []) hrest.symm).elim
        | cons d ds =>
          have hd : 0 < d := hp d (by simp)
          simp [blocks] at hrest
          cases h1 : d - 1 with
          | zero =>
            have : d = 1 := by omega
            exact ⟨[], c, ds, by simp [this]⟩
          | succ j => rw [h1] at hrest; simp [List.replicate_succ] at hrest
      | cons b c' =>
        simp at hrest
        obtain ⟨rfl, _⟩ := hrest
        exact (not_true_rep hR1).elim

/-- Two disjoint pairs of neighbouring marks are twins. -/
theorem pairs_blocks (ys : List Nat) (hp : ∀ y ∈ ys, 0 < y) :
    TwoPairs (blocks ys) ↔ Twins ys := by
  constructor
  · rintro ⟨M, hM, R1, R2, hR⟩
    obtain ⟨ys1, y, ys2, hy, e⟩ := rot_blocks_true ys M hM ⟨_, hR⟩
    rw [hR] at e
    simp at e
    cases hz : ys2 ++ ys1 with
    | nil => rw [hz] at e; simp [blocks] at e; exact (not_true_rep (U := []) e.symm).elim
    | cons z zs =>
      have hmem : ∀ x ∈ ys2 ++ ys1, x ∈ ys := by
        intro x hx; rw [hy]; simp at hx ⊢
        rcases hx with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      have hz0 : 0 < z := hp z (hmem z (by rw [hz]; simp))
      rw [hz, blocks] at e
      cases h1 : z - 1 with
      | succ j => rw [h1] at e; simp [List.replicate_succ] at e
      | zero =>
        rw [h1] at e
        simp at e
        obtain ⟨A, a, B, hzs⟩ := pair_inside zs (y - 1) R1 R2
          (fun x hx => hp x (hmem x (by rw [hz]; simp [hx]))) e.symm
        have hz1 : z = 1 := by omega
        have tw : Twins (ys2 ++ (ys1 ++ [y])) := by
          have : ys2 ++ (ys1 ++ [y]) = (ys2 ++ ys1) ++ [y] := by simp
          rw [this, hz, hzs, hz1]
          exact ⟨[], A ++ [a], B ++ [y], by simp, by simp, Or.inr (by simp)⟩
        have := twins_rot ys2 (ys1 ++ [y]) tw
        rw [hy]; simpa using this
  · rintro ⟨L, M, R, e, hM, hLR⟩
    have hne : R ++ L ≠ [] := by
      intro h
      have : R = [] ∧ L = [] := by simpa using h
      rcases hLR with h' | h'
      · exact h' this.2
      · exact h' this.1
    obtain ⟨Xm, hXm⟩ := blocks_last M hM
    obtain ⟨Y, hY⟩ := blocks_last _ hne
    have r1 : Rot (blocks ys) (blocks ((1 :: (M ++ 1 :: R)) ++ L)) := by
      rw [e]; exact rot_blocks L (1 :: (M ++ 1 :: R))
    have hb : blocks ((1 :: (M ++ 1 :: R)) ++ L) = (true :: (Xm ++ true :: true :: Y)) ++ [true] := by
      have : (1 :: (M ++ 1 :: R)) ++ L = 1 :: (M ++ 1 :: (R ++ L)) := by simp
      rw [this, blocks, blocks_append, blocks, hXm, hY]
      simp
    rw [hb] at r1
    exact ⟨_, rot_trans r1 (rot_last _ true), Xm, Y, rfl⟩

/-! ## 6. The marks of a word are a rotation of its stretches written out -/

/-- The ordinary gaps of a word, with one more marked gap, are its runs written out. -/
theorem gaps_blocks : ∀ (a : Bool) (w : Word), gaps (a :: w) ++ [true] = blocks (rle (a :: w))
  | a, [] => rfl
  | a, b :: w => by
    have ih := gaps_blocks b w
    obtain ⟨_, hpos, hne⟩ := rle_spec b w
    by_cases e : a = b
    · subst e
      have hr : rle (a :: a :: w) = bump (rle (a :: w)) := by simp [rle]
      have hg : gaps (a :: a :: w) = false :: gaps (a :: w) := by simp [gaps]
      rw [hr, hg]
      cases hx : rle (a :: w) with
      | nil => exact absurd hx hne
      | cons x xs =>
        rw [hx] at ih hpos
        have hx0 : 0 < x := hpos x (by simp)
        simp only [bump, blocks] at ih ⊢
        rw [List.cons_append, ih]
        cases x with
        | zero => omega
        | succ x => simp [List.replicate_succ]
    · have hr : rle (a :: b :: w) = 1 :: rle (b :: w) := by simp [rle, e]
      have hg : gaps (a :: b :: w) = true :: gaps (b :: w) := by
        simp [gaps]; cases a <;> cases b <;> simp_all
      rw [hr, hg, List.cons_append, ih]
      simp [blocks]

/-- **The link.** When a word has a marked gap for the target `t`, its marks are a rotation of its
stretches written out as gaps. -/
theorem marks_rot (w : Word) (t : Nat) (h : 1 ≤ chosen (marks (odd t) w)) :
    Rot (marks (odd t) w) (blocks (arcs t (rle w))) := by
  cases w with
  | nil => simp [marks, chosen] at h
  | cons a w =>
    have hc := marks_count a w t
    rw [← rle_length] at hc
    obtain ⟨_, hpos, hne⟩ := rle_spec a w
    have hgb := gaps_blocks a w
    have hm : marks (odd t) (a :: w) = gaps (a :: w) ++ [closing (odd t) (a :: w)] := rfl
    cases hcl : closing (odd t) (a :: w) with
    | true =>
      rw [hm, hcl, hgb] at hc ⊢
      rw [chosen_blocks] at hc
      have hpar : (rle (a :: w)).length % 2 = t % 2 := by
        apply Classical.byContradiction
        intro hn
        rw [if_neg hn] at hc
        have : 0 < (rle (a :: w)).length := by
          cases h' : rle (a :: w) with
          | nil => exact absurd h' hne
          | cons _ _ => simp
        omega
      unfold arcs
      rw [if_pos hpar]
      exact rot_refl _
    | false =>
      rcases snoc_cases (rle (a :: w)) with h0 | ⟨xs', x, hx⟩
      · exact absurd h0 hne
      · have hx0 : 0 < x := hpos x (by rw [hx]; simp)
        rw [hx, blocks_append] at hgb
        have hg : gaps (a :: w) = blocks xs' ++ List.replicate (x - 1) false := by
          have hb1 : blocks [x] = List.replicate (x - 1) false ++ [true] := rfl
          rw [hb1, ← List.append_assoc] at hgb
          exact List.append_cancel_right hgb
        have hmk : marks (odd t) (a :: w) = blocks xs' ++ List.replicate x false := by
          rw [hm, hcl, hg, List.append_assoc]
          congr 1
          cases x with
          | zero => omega
          | succ x => simp [List.replicate_succ']
        rw [hmk] at h hc ⊢
        rw [chosen_append, chosen_none, chosen_blocks] at h hc
        rw [hx] at hc
        simp at hc
        have hpar : ¬ (xs'.length + 1) % 2 = t % 2 := by
          intro hp
          rw [if_pos hp] at hc
          omega
        unfold arcs
        rw [hx]
        simp only [List.length_append, List.length_singleton]
        rw [if_neg hpar]
        cases xs' with
        | nil => simp at h
        | cons x0 mid =>
          have hx00 : 0 < x0 := hpos x0 (by rw [hx]; simp)
          rw [List.cons_append, pooled_snoc]
          refine ⟨List.replicate (x0 - 1) false ++ true :: blocks mid, List.replicate x false, ?_, ?_⟩
          · simp [blocks]
          · simp only [blocks]
            rw [← List.append_assoc, List.replicate_append_replicate]
            congr 2
            omega

/-! ## 7. From Lean 02 to marked-gap positions -/

/-- **Cyclic spacing.** With exactly `t` marked gaps, every stretch holds at least three signs
exactly when no two marked gaps are one or two places apart round the circle. -/
theorem spacing_iff (w : Word) (t : Nat) (ht : 2 ≤ t) (hT : chosen (marks (odd t) w) = t) :
    (∀ x ∈ arcs t (rle w), 3 ≤ x) ↔ ¬ Close (marks (odd t) w) := by
  have hr := marks_rot w t (by omega)
  have hl : (arcs t (rle w)).length = t := by rw [arcs_length]; exact hT
  have hc : Close (marks (odd t) w) ↔ Close (blocks (arcs t (rle w))) :=
    ⟨close_rot hr, close_rot (rot_symm hr)⟩
  rw [hc, close_blocks _ (by omega)]
  constructor
  · rintro h ⟨y, hy, h2⟩
    have := h y hy
    omega
  · intro h x hx
    apply Nat.le_of_not_lt
    intro hlt
    exact h ⟨x, hx, by omega⟩

/-- **Disjoint adjacent pairs.** Twins among the stretches are exactly two disjoint pairs of
neighbouring marked gaps round the circle. -/
theorem pairs_iff (w : Word) (t : Nat) (hT : 1 ≤ chosen (marks (odd t) w)) :
    Twins (arcs t (rle w)) ↔ TwoPairs (marks (odd t) w) := by
  have hr := marks_rot w t hT
  rw [← pairs_blocks _ (arcs_pos w t)]
  exact ⟨pairs_rot (rot_symm hr), pairs_rot hr⟩

/-- **The radius-two classification in marked-gap positions.** For a target `t ≥ 2`, with `T`
marked gaps, a word keeps `t` runs under every loss of at most two signs exactly when
`T ≥ t + 4`, or `T = t` and no two marked gaps are one or two places apart round the circle, or
`T = t + 2` and there are no two disjoint pairs of neighbouring marked gaps. -/
theorem radius_two_gaps (w : Word) (t : Nat) (ht : 2 ≤ t) :
    Robust w t 2 ↔
      t + 4 ≤ chosen (marks (odd t) w) ∨
      (chosen (marks (odd t) w) = t ∧ ¬ Close (marks (odd t) w)) ∨
      (chosen (marks (odd t) w) = t + 2 ∧ ¬ TwoPairs (marks (odd t) w)) := by
  rw [radius_two_marks w t ht]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, (spacing_iff w t ht h1).mp h2⟩)
    · exact Or.inr (Or.inr ⟨h1, fun hp => h2 ((pairs_iff w t (by omega)).mpr hp)⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, (spacing_iff w t ht h1).mpr h2⟩)
    · exact Or.inr (Or.inr ⟨h1, fun hp => h2 ((pairs_iff w t (by omega)).mp hp)⟩)

/-! ## 8. Examples

`A` is `true` and `B` is `false`. Marks are computed by `decide` from QuillCircle's definitions. A
witness for `Close` or `TwoPairs` is a rotation written out and checked by `decide`; the verdict on
the removal test then comes from `radius_two_gaps`. For the words that pass, the test is decided
from the cost of Lean 01, and `radius_two_gaps` gives the absence of the pattern. -/

-- A A A B B B at target 2: marks F F T F F T, two marks three apart. Passes, so not Close.
example : marks (odd 2) [true, true, true, false, false, false] =
    [false, false, true, false, false, true] := by decide
set_option maxRecDepth 20000 in
example : ¬ Close (marks (odd 2) [true, true, true, false, false, false]) := by
  have hr : Robust [true, true, true, false, false, false] 2 2 :=
    (robust_iff_lt _ 2 2 (by decide)).mpr (by decide)
  have hT : chosen (marks (odd 2) [true, true, true, false, false, false]) = 2 := by decide
  rcases (radius_two_gaps _ 2 (Nat.le_refl 2)).mp hr with h | ⟨_, h⟩ | ⟨h, _⟩
  · omega
  · exact h
  · omega

-- A A B B B B at target 2: marks F T F F F T. The closing gap and gap 1 are two apart round the
-- circle: read from the closing gap, T F T F F F. Close, so the test fails.
example : Close (marks (odd 2) [true, true, false, false, false, false]) :=
  ⟨[true, false, true, false, false, false],
    ⟨[false, true, false, false, false], [true], by decide, rfl⟩, Or.inr ⟨[false, false, false], rfl⟩⟩
example : ¬ Robust [true, true, false, false, false, false] 2 2 := by
  intro hr
  have hT : chosen (marks (odd 2) [true, true, false, false, false, false]) = 2 := by decide
  have hc : Close (marks (odd 2) [true, true, false, false, false, false]) :=
    ⟨[true, false, true, false, false, false],
      ⟨[false, true, false, false, false], [true], by decide, rfl⟩, Or.inr ⟨[false, false, false], rfl⟩⟩
  rcases (radius_two_gaps _ 2 (Nat.le_refl 2)).mp hr with h | ⟨_, h⟩ | ⟨h, _⟩
  · omega
  · exact h hc
  · omega

-- A B B A B B at target 2: marks T F T T F T. Read from the closing gap: T T F T T F, two disjoint
-- pairs of neighbouring marks. The test fails.
example : TwoPairs (marks (odd 2) [true, false, false, true, false, false]) :=
  ⟨[true, true, false, true, true, false],
    ⟨[true, false, true, true, false], [true], by decide, rfl⟩, [false], [false], rfl⟩

-- A B B A A B at target 2: marks T F T F T T, gaps 0 to 5, the closing gap last. The only pairs of
-- neighbouring marks are gaps 4, 5 and gaps 5, 0, which share gap 5. Passes, so not TwoPairs.
example : marks (odd 2) [true, false, false, true, true, false] =
    [true, false, true, false, true, true] := by decide
set_option maxRecDepth 20000 in
example : ¬ TwoPairs (marks (odd 2) [true, false, false, true, true, false]) := by
  have hr : Robust [true, false, false, true, true, false] 2 2 :=
    (robust_iff_lt _ 2 2 (by decide)).mpr (by decide)
  have hT : chosen (marks (odd 2) [true, false, false, true, true, false]) = 4 := by decide
  rcases (radius_two_gaps _ 2 (Nat.le_refl 2)).mp hr with h | ⟨h, _⟩ | ⟨_, h⟩
  · omega
  · omega
  · exact h

-- Astra's fifteen-letter word A B B B A B B B A A A B B A A at target 5 (Lean 02 audit, §3).
-- Marks T F F T T F F T F F T F T F T: seven marks, t + 2. Read from the closing gap the pairs
-- (14, 0) and (3, 4) are disjoint, so the test fails.
example : marks (odd 5) [true, false, false, false, true, false, false, false, true, true, true,
    false, false, true, true] =
    [true, false, false, true, true, false, false, true, false, false, true, false, true, false, true] := by
  decide
example : ¬ Robust [true, false, false, false, true, false, false, false, true, true, true,
    false, false, true, true] 5 2 := by
  intro hr
  have hT : chosen (marks (odd 5) [true, false, false, false, true, false, false, false, true, true,
      true, false, false, true, true]) = 7 := by decide
  have hp : TwoPairs (marks (odd 5) [true, false, false, false, true, false, false, false, true, true,
      true, false, false, true, true]) :=
    ⟨[true, true, false, false, true, true, false, false, true, false, false, true, false, true, false],
      ⟨[true, false, false, true, true, false, false, true, false, false, true, false, true, false],
        [true], by decide, rfl⟩,
      [false, false], [false, false, true, false, false, true, false, true, false], rfl⟩
  rcases (radius_two_gaps _ 5 (by decide)).mp hr with h | ⟨h, _⟩ | ⟨_, h⟩
  · omega
  · omega
  · exact h hp

end QuillGaps

#print axioms QuillGaps.rot_trans
#print axioms QuillGaps.close_blocks
#print axioms QuillGaps.pairs_blocks
#print axioms QuillGaps.gaps_blocks
#print axioms QuillGaps.marks_rot
#print axioms QuillGaps.spacing_iff
#print axioms QuillGaps.pairs_iff
#print axioms QuillGaps.radius_two_gaps
