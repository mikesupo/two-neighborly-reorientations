import Std

/-!
# Paper II — What the Untouched Wall Still Tells Us
Michael S. Moniz • Solo Artificial Intelligence Laboratory
Lean 4.19.0 • finite sign and erasure layer

A word lists strict signs in sweep order. Inconclusive readings and ties
are omitted. A surviving word is any sublist with a bounded length loss.
There is no assumption here about the location of lost readings.
-/

namespace PaperII

abbrev Word := List Bool

/-- Greedily count alternating leads, looking first for b. -/
def seek (b : Bool) : Word → Nat
  | [] => 0
  | x :: w => if x = b then 1 + seek (!b) w else seek b w

/-- Number of runs, including the initial lead, zero on the empty word. -/
def runs : Word → Nat
  | [] => 0
  | b :: w => 1 + seek (!b) w

/-- Alternating from a specified first sign. -/
def Alternates (b : Bool) : Word → Prop
  | [] => True
  | x :: w => x = b ∧ Alternates (!b) w

/-- Every deletion of at most q readings retains m alternating leads. -/
def Robust (w : Word) (m q : Nat) : Prop :=
  ∀ v : Word, v.Sublist w → w.length ≤ v.length + q → m ≤ runs v

theorem seek_gap (b : Bool) (w : Word) : seek b w ≤ 1 + seek (!b) w := by
  induction w generalizing b with
  | nil => simp [seek]
  | cons a w ih =>
    have h := ih b
    cases a <;> cases b <;> simp [seek] at * <;> omega

theorem seek_le_runs (b : Bool) (w : Word) : seek b w ≤ runs w := by
  cases w with
  | nil => simp [seek, runs]
  | cons a w => cases a <;> cases b <;> simp [seek, runs] <;> omega

theorem seek_mono {v w : Word} (h : v.Sublist w) (b : Bool) :
    seek b v ≤ seek b w := by
  induction h generalizing b with
  | slnil => exact Nat.le_refl _
  | @cons v w a h ih =>
    have ht := ih b
    simp only [seek]
    split
    · exact Nat.le_trans ht (seek_gap b w)
    · exact ht
  | cons₂ a h ih =>
    simp only [seek]
    split
    · exact Nat.add_le_add_left (ih (!b)) 1
    · exact ih b

theorem runs_mono {v w : Word} (h : v.Sublist w) : runs v ≤ runs w := by
  cases v with
  | nil => exact Nat.zero_le _
  | cons a v =>
    have t := Nat.le_trans (seek_mono h a) (seek_le_runs a w)
    simpa [seek, runs] using t

theorem seek_attained (b : Bool) (w : Word) :
    ∃ v : Word, v.Sublist w ∧ Alternates b v ∧ v.length = seek b w := by
  induction w generalizing b with
  | nil => exact ⟨[], List.Sublist.refl [], trivial, rfl⟩
  | cons a w ih =>
    by_cases e : a = b
    · subst a
      obtain ⟨v, hv, ha, hl⟩ := ih (!b)
      exact ⟨b :: v, hv.cons₂ b, ⟨rfl, ha⟩, by simp [seek, hl, Nat.add_comm]⟩
    · obtain ⟨v, hv, ha, hl⟩ := ih b
      exact ⟨v, hv.cons a, ha, by simp [seek, e, hl]⟩

theorem alt_length {b : Bool} {w : Word} (h : Alternates b w) :
    w.length = seek b w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨rfl,ht⟩ := h
    simp [seek, ih ht, Nat.add_comm]

/-- The counter really computes a longest alternating subsequence. -/
theorem witness_iff (w : Word) (m : Nat) :
    m ≤ runs w ↔ ∃ b : Bool, ∃ v : Word, v.Sublist w ∧ Alternates b v ∧ m ≤ v.length := by
  constructor
  · intro h
    cases w with
    | nil => exact ⟨true, [], List.Sublist.refl [], trivial, h⟩
    | cons b w =>
      obtain ⟨v,hv,ha,hl⟩ := seek_attained b (b :: w)
      exact ⟨b,v,hv,ha,by rw [hl]; simpa [seek, runs] using h⟩
  · rintro ⟨b,v,hv,ha,hl⟩
    rw [alt_length ha] at hl
    exact Nat.le_trans hl (Nat.le_trans (seek_mono hv b) (seek_le_runs b w))

/-- Alternating original run slots. A zero is an empty slot, so its
neighbors may merge. The function expands to the actual signed word. -/
def expand (b : Bool) : List Nat → Word
  | [] => []
  | a :: xs => List.replicate a b ++ expand (!b) xs

def Above (q : Nat) (xs : List Nat) : Prop := ∀ a ∈ xs, q < a

@[simp] theorem above_cons (q a : Nat) (xs : List Nat) :
    Above q (a :: xs) ↔ q < a ∧ Above q xs := by simp [Above]

@[simp] theorem length_expand (b : Bool) (xs : List Nat) :
    (expand b xs).length = xs.sum := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => simp only [expand, List.length_append, List.length_replicate, ih, List.sum_cons]

theorem prefix_skip (b : Bool) (a : Nat) (w : Word) :
    seek (!b) (List.replicate a b ++ w) = seek (!b) w := by
  induction a with
  | zero => rfl
  | succ n ih => cases b <;> simp [List.replicate_succ,seek] at * <;> assumption

@[simp] theorem runs_pos (b : Bool) (a : Nat) (xs : List Nat) :
    runs (expand b ((a+1) :: xs)) = 1 + seek (!b) (expand (!b) xs) := by
  simp only [expand,List.replicate_succ,List.cons_append,runs,prefix_skip]

@[simp] theorem seek_pos (b : Bool) (a : Nat) (xs : List Nat) :
    seek b (expand b ((a+1) :: xs)) = 1 + seek (!b) (expand (!b) xs) := by
  simp only [expand,List.replicate_succ,List.cons_append,seek,if_true,prefix_skip]

@[simp] theorem expand_zero (b : Bool) (xs : List Nat) :
    expand b (0 :: xs) = expand (!b) xs := by rfl

theorem runs_cap (b : Bool) (xs : List Nat) : runs (expand b xs) ≤ xs.length := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have hh := ih (!b)
    have hk := seek_le_runs (!b) (expand (!b) xs)
    cases a <;> simp only [List.length_cons, runs_pos, expand_zero] <;> omega

theorem seek_full (b : Bool) (xs : List Nat) :
    xs.length ≤ seek b (expand b xs) ↔ Above 0 xs := by
  induction xs generalizing b with
  | nil => simp [Above]
  | cons a xs ih =>
    cases a with
    | zero =>
      have h := Nat.le_trans (seek_le_runs b (expand (!b) xs)) (runs_cap (!b) xs)
      simp only [expand_zero,above_cons,List.length_cons]
      omega
    | succ a =>
      rw [seek_pos,above_cons,List.length_cons, ← ih (!b)]
      omega

theorem runs_full (b : Bool) (xs : List Nat) :
    xs.length ≤ runs (expand b xs) ↔ Above 0 xs := by
  cases xs with
  | nil => simp [Above]
  | cons a xs =>
    cases a with
    | zero =>
      have h := runs_cap (!b) xs
      simp only [expand_zero,above_cons,List.length_cons]
      omega
    | succ a =>
      rw [runs_pos,above_cons,List.length_cons, ← seek_full (!b) xs]
      omega

/-- When the next required sign is fixed, losing an interior slot cannot
be repaired by one spare final slot. -/
theorem seek_spare (b : Bool) (xs : List Nat) (z : Nat) :
    xs.length ≤ seek b (expand b (xs ++ [z])) ↔ Above 0 xs := by
  induction xs generalizing b with
  | nil => simp [Above]
  | cons a xs ih =>
    cases a with
    | succ n =>
      rw [List.cons_append, seek_pos, above_cons, List.length_cons, ← ih (!b)]
      omega
    | zero =>
      have aux : seek b (expand (!b) (xs ++ [z])) ≤ xs.length := by
        cases xs with
        | nil =>
          have h := prefix_skip (!b) z []
          simp only [Bool.not_not, seek] at h
          exact Nat.le_of_eq h
        | cons n ys =>
          have h := Nat.le_trans (seek_le_runs b (expand b (ys ++ [z]))) (runs_cap b (ys ++ [z]))
          have he := prefix_skip (!b) n (expand b (ys ++ [z]))
          simp only [Bool.not_not] at he
          change seek b (List.replicate n (!b) ++ expand (!(!b)) (ys ++ [z])) ≤ _
          rw [Bool.not_not, he]
          simpa only [List.length_append,List.length_cons,List.length_nil] using h
      rw [List.cons_append,expand_zero,above_cons,List.length_cons]
      omega

theorem above_last (q : Nat) (xs : List Nat) (z : Nat) :
    Above q (xs ++ [z]) ↔ Above q xs ∧ q < z := by
  induction xs <;> simp_all [Above, and_assoc, or_imp, forall_and]

theorem runs_spare (b : Bool) (a : Nat) (xs : List Nat) (z : Nat) :
    xs.length + 1 ≤ runs (expand b (a :: (xs ++ [z]))) ↔
    Above 0 xs ∧ 0 < a + z := by
  cases a with
  | zero =>
    rw [expand_zero, Nat.zero_add, ← above_last 0 xs z, ← runs_full (!b)]
    simp
  | succ n =>
    rw [runs_pos, ← seek_spare (!b) xs z]
    omega

/-- Pointwise thinning. No run slot may grow. -/
def Thins : List Nat → List Nat → Prop
  | [], [] => True
  | a :: xs, d :: ys => d ≤ a ∧ Thins xs ys
  | _, _ => False

theorem thin_refl (xs : List Nat) : Thins xs xs := by
  induction xs <;> simp_all [Thins]

theorem thin_length {xs ys : List Nat} (h : Thins xs ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Thins]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons d ys => rw [List.length_cons,List.length_cons,ih h.2]

theorem thin_sum {xs ys : List Nat} (h : Thins xs ys) : ys.sum ≤ xs.sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Thins]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons d ys => exact Nat.add_le_add h.1 (ih h.2)

theorem thin_sublist (b : Bool) {xs ys : List Nat} (h : Thins xs ys) :
    (expand b ys).Sublist (expand b xs) := by
  induction xs generalizing b ys with
  | nil => cases ys <;> simp_all [Thins]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons d ys =>
      have hd : (List.replicate d b).Sublist (List.replicate a b) :=
        List.sublist_replicate_iff.mpr ⟨d,h.1,rfl⟩
      exact hd.append (ih (!b) h.2)

/-- Any deletion pattern on actual readings induces a slotwise thinning,
even if neighboring surviving signs are identical. -/
theorem sublist_thin (b : Bool) (xs : List Nat) (v : Word)
    (h : v.Sublist (expand b xs)) : ∃ ys, Thins xs ys ∧ v = expand b ys := by
  induction xs generalizing b v with
  | nil => exact ⟨[],trivial,List.sublist_nil.mp h⟩
  | cons a xs ih =>
    rw [expand,List.sublist_append_iff] at h
    obtain ⟨u,w,rfl,hp,ht⟩ := h
    obtain ⟨d,hd,rfl⟩ := List.sublist_replicate_iff.mp hp
    obtain ⟨ys,hy,rfl⟩ := ih (!b) w ht
    exact ⟨d::ys,⟨hd,hy⟩,rfl⟩

theorem robust_expand (b : Bool) (xs : List Nat) (m q : Nat) :
    Robust (expand b xs) m q ↔
    ∀ ys, Thins xs ys → xs.sum ≤ ys.sum + q → m ≤ runs (expand b ys) := by
  constructor
  · intro h ys t e
    exact h _ (thin_sublist b t) (by simpa only [length_expand] using e)
  · intro h v hv he
    obtain ⟨ys,hy,rfl⟩ := sublist_thin b xs v hv
    exact h ys hy (by simpa only [length_expand] using he)

theorem above_safe (xs : List Nat) (q : Nat) :
    (∀ ys, Thins xs ys → xs.sum ≤ ys.sum + q → Above 0 ys) ↔ Above q xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; simp [Above]
    · intro h ys ht _; cases ys <;> simp_all [Thins, Above]
  | cons a xs ih =>
    rw [above_cons]
    constructor
    · intro h
      constructor
      · by_cases e : a ≤ q
        · have k := h (0::xs) ⟨Nat.zero_le a,thin_refl xs⟩ (by simp; omega)
          have f := (above_cons ..).mp k
          omega
        · omega
      · apply ih.mp
        intro ys hy hl
        have k := h (a::ys) ⟨Nat.le_refl _,hy⟩ (by simp only [List.sum_cons]; omega)
        exact ((above_cons ..).mp k).2
    · rintro ⟨ha,hx⟩ ys ht hs
      cases ys with
      | nil => contradiction
      | cons d ys =>
        have hd := ht.1
        have he := thin_sum ht.2
        simp only [List.sum_cons] at hs
        rw [above_cons]
        exact ⟨by omega,ih.mpr hx ys ht.2 (by omega)⟩

/-- Exactly m slots. An arbitrary q losses are survivable iff every
slot has at least q+1 eligible readings. -/
theorem exact_groups (b : Bool) (xs : List Nat) (q : Nat) :
    Robust (expand b xs) xs.length q ↔ Above q xs := by
  rw [robust_expand, ← above_safe xs q]
  constructor
  · intro h ys ht hs
    exact (runs_full b ys).mp (by rw [thin_length ht]; exact h ys ht hs)
  · intro h ys ht hs
    rw [← thin_length ht, runs_full]
    exact h ys ht hs

theorem sum_last (xs : List Nat) (z : Nat) :
    (xs ++ [z]).sum = xs.sum + z := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem thin_last {xs ys : List Nat} (h : Thins xs ys) {z d : Nat} (hd : d ≤ z) :
    Thins (xs ++ [z]) (ys ++ [d]) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨hd,trivial⟩
    | cons => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons c ys => exact ⟨h.1,ih h.2⟩

theorem thin_split (xs : List Nat) (z : Nat) {ys : List Nat}
    (h : Thins (xs ++ [z]) ys) :
    ∃ us d, ys = us ++ [d] ∧ Thins xs us ∧ d ≤ z := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons d ds =>
      cases ds with
      | nil => exact ⟨[],d,rfl,trivial,h.1⟩
      | cons => simp [Thins] at h
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons c ys =>
      obtain ⟨us,d,rfl,hu,hd⟩ := ih h.2
      exact ⟨c::us,d,rfl,⟨h.1,hu⟩,hd⟩

/-- One extra run. Interior groups are single runs. The two end
runs together form the last group, with a shared erasure budget. -/
theorem endpoint_pool (b : Bool) (a : Nat) (xs : List Nat) (z q : Nat) :
    Robust (expand b (a :: (xs ++ [z]))) (xs.length + 1) q ↔
      Above q xs ∧ q < a + z := by
  rw [robust_expand]
  constructor
  · intro h
    constructor
    · apply (above_safe xs q).mp
      intro us hu hs
      have hh := h (a :: (us ++ [z])) ⟨Nat.le_refl _,thin_last hu (Nat.le_refl _)⟩
        (by simp only [List.sum_cons,sum_last]; omega)
      rw [← thin_length hu,runs_spare] at hh
      exact hh.1
    · by_cases e : a + z ≤ q
      · have k := h (0 :: (xs ++ [0])) ⟨Nat.zero_le _,thin_last (thin_refl xs) (Nat.zero_le _)⟩
          (by simp only [List.sum_cons,sum_last]; omega)
        rw [runs_spare] at k
        omega
      · omega
  · rintro ⟨hx,haz⟩ ys ht hs
    cases ys with
    | nil => contradiction
    | cons c ys =>
      obtain ⟨us,d,rfl,hu,hd⟩ := thin_split xs z ht.2
      have hc : c ≤ a := ht.1
      have he := thin_sum hu
      simp only [List.sum_cons,sum_last] at hs
      rw [← thin_length hu,runs_spare]
      exact ⟨(above_safe xs q).mpr hx us hu (by omega),by omega⟩

theorem encode_nonempty (b : Bool) (w : Word) :
    ∃ a : Nat, ∃ xs : List Nat,
      b::w = expand b ((a+1)::xs) ∧ Above 0 xs := by
  induction w generalizing b with
  | nil => exact ⟨0,[],rfl, by simp [Above]⟩
  | cons c w ih =>
    obtain ⟨a,xs,he,hx⟩ := ih c
    by_cases eq : c = b
    · subst c
      exact ⟨a+1,xs,by rw [he]; rfl,hx⟩
    · have hc : (!b) = c := by cases b <;> cases c <;> simp_all
      refine ⟨0,(a+1)::xs,?_,(above_cons ..).mpr ⟨Nat.succ_pos _,hx⟩⟩
      change b :: c :: w = b :: expand (!b) ((a+1)::xs)
      rw [hc,he]

/-- Each word admits an encoding with exactly its actual run count. -/
theorem encode (w : Word) :
    ∃ b : Bool, ∃ xs : List Nat, w = expand b xs ∧ runs w = xs.length := by
  cases w with
  | nil => exact ⟨true,[],rfl,rfl⟩
  | cons b w =>
    obtain ⟨a,xs,he,hx⟩ := encode_nonempty b w
    refine ⟨b,(a+1)::xs,he,?_⟩
    rw [he]
    exact Nat.le_antisymm (runs_cap ..)
      ((runs_full ..).mpr ((above_cons ..).mpr ⟨Nat.succ_pos _,hx⟩))

theorem sum_bound {xs : List Nat} {q : Nat} (h : Above q xs) :
    xs.length * (q + 1) ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [above_cons] at h
    rw [List.length_cons,Nat.succ_mul,List.sum_cons]
    have t := ih h.2
    omega

theorem lower_bound {w : Word} {m q : Nat}
    (cap : runs w ≤ m + 1) (safe : Robust w m q) :
    m * (q+1) ≤ w.length := by
  have init : m ≤ runs w := safe w (List.Sublist.refl w) (by omega)
  obtain ⟨b,xs,rfl,eq⟩ := encode w
  rw [eq] at cap init
  rw [length_expand]
  by_cases e : m = xs.length
  · subst m
    exact sum_bound ((exact_groups ..).mp safe)
  · by_cases hm : m = 0
    · simp [hm]
    cases xs with
    | nil => simp at eq cap init e; omega
    | cons a xs =>
      rcases List.eq_nil_or_concat xs with h | ⟨ys,z,h⟩
      · subst xs; simp at eq cap init e; omega
      · rw [List.concat_eq_append] at h
        subst xs
        simp only [List.length_cons,List.length_append,List.length_nil] at eq cap init e
        have em : m = ys.length + 1 := by omega
        rw [em] at safe ⊢
        obtain ⟨hi,he⟩ := (endpoint_pool ..).mp safe
        have bound := sum_bound hi
        rw [Nat.succ_mul,List.sum_cons,sum_last]
        omega

def paired (m q : Nat) : Word := expand true (List.replicate m (q+1))

theorem paired_works (m q : Nat) :
    runs (paired m q) = m ∧ Robust (paired m q) m q ∧
    (paired m q).length = m * (q+1) := by
  have h : Above q (List.replicate m (q+1)) := by
    intro a ha
    have ht := (List.mem_replicate.mp ha).2
    omega
  have h0 : Above 0 (List.replicate m (q+1)) := by
    intro a ha
    exact Nat.lt_of_le_of_lt (Nat.zero_le q) (h a ha)
  have hu := (runs_full true _).mpr h0
  have he := Nat.le_antisymm (runs_cap true _) hu
  have hs := (exact_groups true _ q).mpr h
  simp only [List.length_replicate] at he hs
  exact ⟨he,hs,by simp [paired,List.sum_replicate_nat]⟩

/-- Sharp minimum, formulated as an equivalence for an arbitrary budget n.
The lower bound ranges over every ordered binary word with at most m+1
runs. The upper bound uses an explicit schedule of m groups of q+1. -/
theorem minimum_budget (m q n : Nat) :
    (∃ w : Word, w.length ≤ n ∧ runs w ≤ m + 1 ∧ Robust w m q) ↔
      m * (q + 1) ≤ n := by
  constructor
  · rintro ⟨w,hn,cap,safe⟩
    exact Nat.le_trans (lower_bound cap safe) hn
  · intro hn
    obtain ⟨he,hs,hl⟩ := paired_works m q
    exact ⟨paired m q,by omega,by omega,hs⟩

theorem ten_readings (n : Nat) :
    (∃ w : Word, w.length ≤ n ∧ runs w ≤ 6 ∧ Robust w 5 1) ↔
      10 ≤ n := minimum_budget 5 1 n

theorem five_pairs :
    Robust [true,true,false,false,true,true,false,false,true,true] 5 1 :=
  (paired_works 5 1).2.1

theorem sum_rigid {xs : List Nat} {q : Nat} (h : Above q xs)
    (hs : xs.sum ≤ xs.length * (q+1)) :
    xs = List.replicate xs.length (q+1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := (above_cons ..).mp h
    have hb := sum_bound ht
    rw [List.sum_cons,List.length_cons,Nat.succ_mul] at hs
    rw [List.length_cons,List.replicate_succ]
    exact List.cons.injEq .. |>.mpr ⟨by omega, ih ht (by omega)⟩

/-- The only ten-reading successes, with choice of the first sign. -/
theorem four_patterns (w : Word) :
    (w.length = 10 ∧ runs w ≤ 6 ∧ Robust w 5 1) ↔
    ∃ b : Bool, w = expand b [2,2,2,2,2] ∨ w = expand b [1,2,2,2,2,1] := by
  constructor
  · rintro ⟨hl,hc,hr⟩
    have hb : 5 ≤ runs w := hr w (List.Sublist.refl w) (by omega)
    cases w with
    | nil => contradiction
    | cons b w =>
      obtain ⟨a,xs,he,hx⟩ := encode_nonempty b w
      rw [he] at hl hc hr hb ⊢
      rw [length_expand] at hl
      have h0 : Above 0 ((a+1)::xs) := (above_cons ..).mpr ⟨Nat.succ_pos _,hx⟩
      have ht := Nat.le_antisymm (runs_cap b _) ((runs_full b _).mpr h0)
      rw [ht,List.length_cons] at hb hc
      refine ⟨b,?_⟩
      by_cases e : xs.length = 4
      · left
        have h := (exact_groups b ((a+1)::xs) 1).mp (by simpa only [List.length_cons,e] using hr)
        have hh := sum_rigid h (by rw [List.length_cons,e,hl]; decide)
        rw [List.length_cons,e] at hh
        exact congrArg (expand b) hh
      · rcases List.eq_nil_or_concat xs with h | ⟨us,z,h⟩
        · subst xs; simp at hb
        · rw [List.concat_eq_append] at h
          subst xs
          simp only [List.length_append,List.length_cons,List.length_nil] at hb hc e
          have hu : us.length = 4 := by omega
          have hz := ((above_last 0 us z).mp hx).2
          obtain ⟨hi,_⟩ := (endpoint_pool b (a+1) us z 1).mp (by rw [hu]; exact hr)
          have hs := sum_bound hi
          rw [hu] at hs
          rw [List.sum_cons,sum_last] at hl
          have hrep := sum_rigid hi (by rw [hu]; omega)
          rw [hu] at hrep
          right
          have ha : a = 0 := by omega
          have hend : z = 1 := by omega
          rw [ha,hend,hrep]
          rfl
  · rintro ⟨b,rfl|rfl⟩
    · exact ⟨by simp, Nat.le_trans (runs_cap b [2,2,2,2,2]) (by decide),
        (exact_groups b [2,2,2,2,2] 1).mpr (by simp [Above])⟩
    · exact ⟨by simp, runs_cap b [1,2,2,2,2,1],
        (endpoint_pool b 1 [2,2,2,2] 1 1).mpr (by simp [Above])⟩

/-- Explicit ties occupy time slots but provide no strict evidence. -/
def strict (w : List (Option Bool)) : Word := w.filterMap id

theorem with_ties_lower {w : List (Option Bool)} {m q : Nat}
    (cap : runs (strict w) ≤ m+1) (safe : Robust (strict w) m q) :
    m * (q+1) ≤ w.length :=
  Nat.le_trans (lower_bound cap safe) (List.length_filterMap_le id w)

theorem no_tie_at_ten {w : List (Option Bool)} (len : w.length = 10)
    (cap : runs (strict w) ≤ 6) (safe : Robust (strict w) 5 1) :
    w = (strict w).map some := by
  have h : 10 ≤ (strict w).length := lower_bound (m:=5) cap safe
  have sub : ∀ v : List (Option Bool), ((strict v).map some).Sublist v := by
    intro v
    induction v with
    | nil => exact List.Sublist.refl _
    | cons x xs ih =>
      cases x with
      | none => exact ih.cons none
      | some b => exact ih.cons₂ (some b)
  have s := sub w
  have le := s.length_le
  exact (s.eq_of_length (by rw [List.length_map] at le ⊢; omega)).symm

/-- Intersect two deletion patterns inside a common parent word. -/
theorem intersect_loss {x y w : Word} (hx : x.Sublist w) (hy : y.Sublist w) :
    ∃ v : Word, v.Sublist x ∧ v.Sublist y ∧ x.length + y.length ≤ v.length + w.length := by
  induction hx generalizing y with
  | slnil =>
    rw [List.sublist_nil.mp hy]
    exact ⟨[],List.Sublist.refl _,List.Sublist.refl _,by simp⟩
  | @cons x w a hx ih =>
    rcases List.sublist_cons_iff.mp hy with h | ⟨u,rfl,h⟩
    · obtain ⟨v,hv,hu,hl⟩ := ih h
      exact ⟨v,hv,hu,by simp only [List.length_cons];omega⟩
    · obtain ⟨v,hv,hu,hl⟩ := ih h
      exact ⟨v,hv,hu.cons a,by simp only [List.length_cons];omega⟩
  | @cons₂ x w a hx ih =>
    rcases List.sublist_cons_iff.mp hy with h | ⟨u,rfl,h⟩
    · obtain ⟨v,hv,hu,hl⟩ := ih h
      exact ⟨v,hv.cons a,hu,by simp only [List.length_cons];omega⟩
    · obtain ⟨v,hv,hu,hl⟩ := ih h
      exact ⟨a::v,hv.cons₂ a,hu.cons₂ a,by simp only [List.length_cons];omega⟩

theorem robust_mono {x w : Word} {m q : Nat} (h : x.Sublist w) (ok : Robust x m q) :
    Robust w m q := by
  intro y hy he
  obtain ⟨v,vx,vy,hl⟩ := intersect_loss h hy
  exact Nat.le_trans (ok v vx (by omega)) (runs_mono vy)

/-- All words obtained by deleting exactly one occurrence. -/
def drops : Word → List Word
  | [] => []
  | a::w => w :: (drops w).map (List.cons a)

theorem one_drop {v w : Word} (h : v.Sublist w) (len : w.length = v.length + 1) :
    v ∈ drops w := by
  induction h with
  | slnil => contradiction
  | @cons v w a h ih =>
    have e := h.eq_of_length (by simp at len; omega)
    rw [e,drops]
    exact List.mem_cons_self
  | @cons₂ v w a h ih =>
    rw [drops]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,ih (by simp at len; omega),rfl⟩)

theorem single_loss {w : Word} {m : Nat} (initial : m ≤ runs w)
    (tests : (drops w).all (fun v => decide (m ≤ runs v)) = true) :
    Robust w m 1 := by
  intro v hv hl
  have he := hv.length_le
  by_cases e : v.length = w.length
  · rw [hv.eq_of_length e]; exact initial
  · exact of_decide_eq_true (List.all_eq_true.mp tests v (one_drop hv (by omega)))

/-- Dropping the six-run hypothesis makes a ten-reading lower bound false. -/
theorem seven_counterexample :
    ∃ w : Word, w.length = 7 ∧ runs w = 7 ∧ Robust w 5 1 := by
  refine ⟨[true,false,true,false,true,false,true],rfl,by decide,?_⟩
  apply single_loss <;> decide

/-! ## Arbitrary eligibility tests on weighted run slots -/

/-- Each original slot contains a list of observations with the same sign.
The signs alternate between slots. Keep only entries passing p. -/
def eligible {α : Type} (p : α → Bool) (b : Bool) : List (List α) → Word
  | [] => []
  | u::us => ((u.filter p).map (fun _ => b)) ++ eligible p (!b) us

def copies {α : Type} (p : α → Bool) (u : List α) : Nat := (u.filter p).length

theorem eligible_eq {α : Type} (p : α → Bool) (b : Bool) (us : List (List α)) :
    eligible p b us = expand b (us.map (copies p)) := by
  induction us generalizing b with
  | nil => rfl
  | cons u us ih =>
    simp only [eligible, List.map_const', ih, List.map_cons, expand, copies]

theorem above_map {α : Type} (p : α → Bool) (us : List (List α)) (q : Nat) :
    Above q (us.map (copies p)) ↔ ∀ u ∈ us, q < copies p u := by
  simp [Above]

theorem threshold_full {α : Type} (p : α → Bool) (b : Bool)
    (us : List (List α)) (q : Nat) :
    Robust (eligible p b us) us.length q ↔ ∀ u ∈ us, q < copies p u := by
  rw [eligible_eq, ← above_map]
  simpa only [List.length_map] using exact_groups b (us.map (copies p)) q

theorem threshold_pool {α : Type} (p : α → Bool) (b : Bool)
    (u : List α) (us : List (List α)) (z : List α) (q : Nat) :
    Robust (eligible p b (u :: (us ++ [z]))) (us.length + 1) q ↔
      (∀ a ∈ us, q < copies p a) ∧ q < copies p (u ++ z) := by
  rw [eligible_eq, ← above_map]
  have hc : copies p (u ++ z) = copies p u + copies p z := by
    simp [copies]
  rw [hc]
  simpa only [List.map_cons,List.map_append,List.map_nil,List.length_map] using
    endpoint_pool b (copies p u) (us.map (copies p)) (copies p z) q

/-! ## Interval uncertainty and the double-radius rule

We use a total preorder, with no dependency on a specific real-number
implementation. A value is classified only if strictly outside [a,b].
A point interval is permitted. -/

section Intervals
variable {α : Type} [LE α] [DecidableLE α]

structure OrderLaws (α : Type) [LE α] : Prop where
  chain : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z
  total : ∀ x y : α, x ≤ y ∨ y ≤ x

/-- Positive if every value is above b, negative if every value is below a. -/
def forced (a b : α) (I : α × α) : Option Bool :=
  if I.1 ≤ b then (if a ≤ I.2 then none else some false) else some true

def readAt (a b x : α) : Option Bool := forced a b (x,x)

def Inside : List (α × α) → List α → Prop
  | [], [] => True
  | I :: Is, x :: xs => (I.1 ≤ x ∧ x ≤ I.2) ∧ Inside Is xs
  | _, _ => False

def Valid (boxes : List (α × α)) : Prop := ∀ I ∈ boxes, I.1 ≤ I.2

theorem forced_sound (law : OrderLaws α) (a b : α) (hab : a ≤ b) {I : α × α} {x : α}
    (h : I.1 ≤ x ∧ x ≤ I.2) {s : Bool} (hs : forced a b I = some s) :
    readAt a b x = some s := by
  by_cases l : I.1 ≤ b
  · by_cases r : a ≤ I.2
    · simp [forced,l,r] at hs
    · have nx : ¬ a ≤ x := fun hx => r (law.chain hx h.2)
      -- A negative box cannot be above b when a ≤ b.
      simp [forced,l,r] at hs
      have hb : x ≤ b := by
        rcases law.total x a with hxa | hax
        · exact law.chain hxa hab
        · contradiction
      simp [readAt,forced,hb,nx,hs]
  · have nx : ¬ x ≤ b := fun hx => l (law.chain h.1 hx)
    simp [forced,l] at hs
    simp [readAt,forced,nx,hs]

theorem forced_attain (law : OrderLaws α) (a b : α) (hab : a ≤ b)
    (I : α × α) (hv : I.1 ≤ I.2) :
    ∃ x, (I.1 ≤ x ∧ x ≤ I.2) ∧ readAt a b x = forced a b I := by
  have refl : ∀ x : α, x ≤ x := fun x => (law.total x x).elim id id
  by_cases h : I.1 ≤ b
  · by_cases g : a ≤ I.2
    · rcases law.total a I.1 with e | e
      · exact ⟨I.1,⟨refl _,hv⟩,by simp [readAt,forced,h,g,e]⟩
      · exact ⟨a,⟨e,g⟩, by simp [readAt,forced,h,g,hab,refl a]⟩
    · have hn : ¬ a ≤ I.1 := fun e => g (law.chain e hv)
      exact ⟨I.1,⟨refl _,hv⟩,by simp [readAt,forced,h,g,hn]⟩
  · exact ⟨I.1,⟨refl _,hv⟩,by simp [readAt,forced,h]⟩

theorem interval_lower (law : OrderLaws α) (a b : α) (hab : a ≤ b)
    {boxes : List (α × α)} {xs : List α} (h : Inside boxes xs) :
    (boxes.filterMap (forced a b)).Sublist (xs.filterMap (readAt a b)) := by
  induction boxes generalizing xs with
  | nil => exact List.nil_sublist _
  | cons I Is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have tail := ih h.2
      cases e : forced a b I with
      | none =>
        cases f : readAt a b x with
        | none => simpa only [List.filterMap_cons,e,f] using tail
        | some s => simpa only [List.filterMap_cons,e,f] using tail.cons s
      | some s =>
        have f := forced_sound law a b hab h.1 e
        simpa only [List.filterMap_cons,e,f] using tail.cons₂ s

theorem interval_attained (law : OrderLaws α) (a b : α) (hab : a ≤ b)
    (boxes : List (α × α)) (hv : Valid boxes) :
    ∃ xs, Inside boxes xs ∧ xs.filterMap (readAt a b) = boxes.filterMap (forced a b) := by
  induction boxes with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons I Is ih =>
    obtain ⟨x,hx,he⟩ := forced_attain law a b hab I (hv I List.mem_cons_self)
    obtain ⟨xs,ht,et⟩ := ih (fun J hj => hv J (List.mem_cons_of_mem _ hj))
    refine ⟨x::xs,⟨hx,ht⟩,?_⟩
    simp only [List.filterMap_cons,he,et]

/-- Exact for a full Cartesian product. Sufficiency also applies to subsets. -/
theorem interval_iff (law : OrderLaws α) (a b : α) (hab : a ≤ b)
    (boxes : List (α × α)) (hv : Valid boxes) (m q : Nat) :
    (∀ xs, Inside boxes xs → Robust (xs.filterMap (readAt a b)) m q) ↔
    Robust (boxes.filterMap (forced a b)) m q := by
  constructor
  · intro H
    obtain ⟨xs,hx,he⟩ := interval_attained law a b hab boxes hv
    rw [← he]; exact H xs hx
  · intro H xs hx
    exact robust_mono (interval_lower law a b hab hx) H

/-- A radius is represented by lower and upper shifts. For ordinary
addition the adjunction below reads x - e ≤ y iff x ≤ y + e. -/
theorem double_radius (law : OrderLaws α) (lo hi : α → α)
    (width : ∀ x, lo x ≤ hi x) (adj : ∀ x y, lo x ≤ y ↔ x ≤ hi y)
    (zero : α) (xs : List α) (m q : Nat) :
    (∀ ys, Inside (xs.map (fun x => (lo x, hi x))) ys →
      Robust (ys.filterMap (readAt (lo zero) (hi zero))) m q) ↔
    Robust (xs.filterMap (readAt (lo (lo zero)) (hi (hi zero)))) m q := by
  have hv : Valid (xs.map (fun x => (lo x, hi x))) := by
    intro I h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact width x
  rw [interval_iff law _ _ (width zero) _ hv, List.filterMap_map]
  have eq : (forced (lo zero) (hi zero)) ∘ (fun x => (lo x,hi x)) =
      readAt (lo (lo zero)) (hi (hi zero)) := by
    funext x
    simp only [Function.comp_apply,readAt,forced]
    simp only [adj x (hi zero),adj (lo zero) x]
  rw [eq]
end Intervals

theorem integer_double_radius (e : Int) (he : 0 ≤ e) (xs : List Int) (m q : Nat) :
    (∀ ys, Inside (xs.map (fun x => (x - e,x + e))) ys →
      Robust (ys.filterMap (readAt (-e) e)) m q) ↔
    Robust (xs.filterMap (readAt (-(2*e)) (2*e))) m q := by
  have law : OrderLaws Int := ⟨by intros; omega,by intros; omega⟩
  have h := double_radius law (fun x => x-e) (fun x => x+e)
    (by intro x; change x-e ≤ x+e; omega)
    (by intro x y; change x-e ≤ y ↔ x ≤ y+e; omega) 0 xs m q
  have h₁ : (0:Int) - e - e = -(2*e) := by omega
  have h₂ : (0:Int) + e + e = 2*e := by omega
  simpa only [h₁,h₂,Int.zero_sub,Int.zero_add,show -e - e = -(2*e) by omega,
    show e + e = 2*e by omega] using h

/-! ## Numerical order statistics for nonnegative integer weights

Selection is defined by splitting possible choices into those using
the new element and those ignoring it. Zero is the missing-value default.
-/

def nthHigh : List Nat → Nat → Nat
  | [], _ => 0
  | a :: xs, 0 => max a (nthHigh xs 0)
  | a :: xs, q+1 => max (nthHigh xs (q+1)) (min a (nthHigh xs q))

def over (t a : Nat) : Bool := decide (t < a)

/-- Characterizes the (q+1)st largest by its strict upper-level counts.
Tied occurrences count separately. -/
theorem nthHigh_cut (xs : List Nat) (q t : Nat) :
    t < nthHigh xs q ↔ q < copies (over t) xs := by
  unfold copies
  simp only [← List.countP_eq_length_filter]
  induction xs generalizing q with
  | nil => simp [nthHigh]
  | cons a xs ih =>
    cases q with
    | zero =>
      rw [nthHigh,List.countP_cons]
      have hz := ih 0
      by_cases h : t < a
      · have e : over t a = true := decide_eq_true h
        rw [if_pos e]
        omega
      · have e : over t a ≠ true := fun he => h (of_decide_eq_true he)
        rw [if_neg e]
        omega
    | succ q =>
      rw [nthHigh,List.countP_cons]
      have hq := ih q
      have hn := ih (q+1)
      by_cases h : t < a
      · have e : over t a = true := decide_eq_true h
        rw [if_pos e]
        omega
      · have e : over t a ≠ true := fun he => h (of_decide_eq_true he)
        rw [if_neg e]
        omega

/-- A nonempty collection of groups, with first group distinguished. -/
def pooledMin (q : Nat) (first : List Nat) : List (List Nat) → Nat
  | [] => nthHigh first q
  | u :: us => min (nthHigh u q) (pooledMin q first us)

theorem pooled_cut (q t : Nat) (first : List Nat) (us : List (List Nat)) :
    t < pooledMin q first us ↔
      (∀ u ∈ us, q < copies (over t) u) ∧ q < copies (over t) first := by
  induction us with
  | nil => simp [pooledMin,nthHigh_cut]
  | cons a us ih =>
    rw [pooledMin,Nat.lt_min,ih,nthHigh_cut]
    simp [and_assoc]

/-- A margin is specified by the complete set of strict thresholds
that survive all erasures. The empty feasible set has margin zero. -/
def IsMargin (b : Bool) (us : List (List Nat)) (m q M : Nat) : Prop :=
  ∀ t : Nat, t < M ↔ Robust (eligible (over t) b us) m q

theorem margin_unique {b : Bool} {us : List (List Nat)} {m q M N : Nat}
    (h : IsMargin b us m q M) (k : IsMargin b us m q N) : M = N := by
  have ha := (h N).trans (k N).symm
  have hb := (h M).trans (k M).symm
  omega

theorem margin_exact (b : Bool) (u : List Nat) (us : List (List Nat)) (q : Nat) :
    IsMargin b (u::us) (us.length+1) q (pooledMin q u us) := by
  intro t
  rw [pooled_cut]
  have e := threshold_full (over t) b (u::us) q
  simpa only [List.length_cons, List.forall_mem_cons, and_comm] using e.symm

theorem margin_pool (b : Bool) (u : List Nat) (us : List (List Nat)) (z : List Nat) (q : Nat) :
    IsMargin b (u :: (us ++ [z])) (us.length+1) q (pooledMin q (u++z) us) := by
  intro t
  rw [pooled_cut, threshold_pool]

/-! ## Conditional application. Paper I supplies the ceiling externally. -/

/-- Under the Paper I bounds, any four certified switches force k = 4.
Here k ≥ 2 must be supplied separately, for instance from a strict lead
and equality of held totals. This does not verify any physical law. -/
theorem four_wall_inference (m k : Nat) (w : Word)
    (hmin : 2 ≤ k) (hmax : k ≤ 4)
    (ceiling : runs w ≤ 2*k - 2) (h : 5 ≤ m) (lead : m ≤ runs w) :
    k = 4 := by omega

theorem retry_budget (m q n : Nat) (positive : 0 < m) :
    (∀ failures : Nat, failures ≤ n → failures ≤ q → m ≤ n - failures) ↔
      m + q ≤ n := by
  constructor
  · intro h
    have e := h (min n q) (by omega) (by omega)
    omega
  · intros
    omega

end PaperII
