/-
  RasPipeLean.Basic: ordered-field facts about `Rat` and finite sums over
  lists of indices. Core Lean 4 only (no Mathlib). The `Rat` helpers and the
  `lsum` library are copied from epanet23-lean (Basic.lean and S4_Network.lean),
  so the two projects share one vocabulary.
-/

namespace RasPipe


theorem mul_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Rat.mul_pos ha hb

theorem mul_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

theorem mul_lt_mul_right' {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  (Rat.mul_lt_mul_right hc).mpr h

theorem mul_le_mul_right' {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

theorem mul_le_mul_left' {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

/-- product of two negatives is positive -/
theorem mul_pos_of_neg_neg {a b : Rat} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h1 : 0 < -a := by grind
  have h2 : 0 < -b := by grind
  have h3 := mul_pos' h1 h2
  have h4 : (-a) * (-b) = a * b := by grind
  grind

theorem mul_self_nonneg' (a : Rat) : 0 ≤ a * a := by
  rcases (Rat.le_total : (0:Rat) ≤ a ∨ a ≤ 0) with h | h
  · exact mul_nonneg' h h
  · have h1 : 0 ≤ -a := by grind
    have h2 := mul_nonneg' h1 h1
    have h3 : (-a) * (-a) = a * a := by grind
    grind

/-- (x - y) * (f x - f y) > 0 whenever f is strictly increasing and x ≠ y. -/
theorem strictMono_cross_pos (f : Rat → Rat)
    (hf : ∀ a b, a < b → f a < f b) (x y : Rat) (hxy : x ≠ y) :
    0 < (f x - f y) * (x - y) := by
  rcases (show x < y ∨ y < x by grind) with h | h
  · have h1 : f x - f y < 0 := by have := hf x y h; grind
    have h2 : x - y < 0 := by grind
    exact mul_pos_of_neg_neg h1 h2
  · have h1 : 0 < f x - f y := by have := hf y x h; grind
    have h2 : 0 < x - y := by grind
    exact mul_pos' h1 h2

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem one_div_pos' {c : Rat} (hc : 0 < c) : 0 < 1 / c := by
  have hc0 : c ≠ 0 := by grind
  rcases (show 1 / c ≤ 0 ∨ 0 < 1 / c by grind) with h1 | h1
  · exfalso
    have h2 : c * (1 / c) ≤ c * 0 := mul_le_mul_left' h1 (Rat.le_of_lt hc)
    have h3 : c * (1 / c) = 1 := by grind
    grind
  · exact h1


/-! ### Finite sums over lists of indices (from epanet23-lean, S4_Network) -/


def lsum : List Nat → (Nat → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + lsum l f

@[simp] theorem lsum_nil (f : Nat → Rat) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (a : Nat) (l : List Nat) (f : Nat → Rat) :
    lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_append (l1 l2 : List Nat) (f : Nat → Rat) :
    lsum (l1 ++ l2) f = lsum l1 f + lsum l2 f := by
  induction l1 with
  | nil => simp <;> grind
  | cons a l ih => simp [ih] <;> grind

theorem lsum_add (l : List Nat) (f g : Nat → Rat) :
    lsum l (fun i => f i + g i) = lsum l f + lsum l g := by
  induction l with
  | nil => simp <;> grind
  | cons a l ih => simp [ih] <;> grind

theorem lsum_sub (l : List Nat) (f g : Nat → Rat) :
    lsum l (fun i => f i - g i) = lsum l f - lsum l g := by
  induction l with
  | nil => simp <;> grind
  | cons a l ih => simp [ih] <;> grind

theorem lsum_mul_left (l : List Nat) (c : Rat) (f : Nat → Rat) :
    lsum l (fun i => c * f i) = c * lsum l f := by
  induction l with
  | nil => simp <;> grind
  | cons a l ih => simp [ih] <;> grind

theorem lsum_congr (l : List Nat) (f g : Nat → Rat) (h : ∀ a ∈ l, f a = g a) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem lsum_zero (l : List Nat) : lsum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, Rat.add_zero]

/-- Swap the order of a double sum. -/
theorem lsum_comm (l1 l2 : List Nat) (F : Nat → Nat → Rat) :
    lsum l1 (fun i => lsum l2 (fun k => F i k)) =
    lsum l2 (fun k => lsum l1 (fun i => F i k)) := by
  induction l1 with
  | nil => simp; exact (lsum_zero l2).symm
  | cons a l ih =>
    simp only [lsum_cons]
    rw [ih, ← lsum_add]

/-- Picking one term out of a sum over 0..N-1 with an indicator. -/
theorem lsum_range_indicator (N j : Nat) (hj : j < N) (x : Nat → Rat) :
    lsum (List.range N) (fun i => if j = i then x i else 0) = x j := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, lsum_append]
    simp only [lsum_cons, lsum_nil]
    by_cases h : j = n
    · subst h
      have : lsum (List.range j) (fun i => if j = i then x i else 0) = 0 := by
        rw [lsum_congr _ _ (fun _ => 0)]
        · exact lsum_zero _
        · intro a ha
          have : a < j := List.mem_range.mp ha
          have hne : ¬ j = a := by omega
          simp [hne]
      rw [this]; simp [Rat.add_zero, Rat.zero_add]
    · have hj' : j < n := by omega
      rw [ih hj']; simp [h, Rat.add_zero]

theorem lsum_nonneg (l : List Nat) (f : Nat → Rat)
    (hnn : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lsum l f := by
  induction l with
  | nil => simp <;> grind
  | cons b l ih =>
    simp only [lsum_cons]
    have h1 := hnn b (by simp)
    have h2 := ih (fun a ha => hnn a (by simp [ha]))
    grind

theorem lsum_nonneg_eq_zero (l : List Nat) (f : Nat → Rat)
    (hnn : ∀ a ∈ l, 0 ≤ f a) (h0 : lsum l f = 0) : ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    have hb := hnn b (by simp)
    have hrest : ∀ a ∈ l, 0 ≤ f a := fun a ha => hnn a (by simp [ha])
    have hl := lsum_nonneg l f hrest
    simp only [lsum_cons] at h0
    have hfb : f b = 0 := by grind
    have hls : lsum l f = 0 := by grind
    intro a ha
    simp at ha
    rcases ha with h | h
    · subst h; exact hfb
    · exact ih hrest hls a h


theorem lsum_le (l : List Nat) (f g : Nat → Rat)
    (h : ∀ a ∈ l, f a ≤ g a) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => simp <;> grind
  | cons b l ih =>
    simp only [lsum_cons]
    have h1 := h b (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    grind

theorem lsum_mul_right (l : List Nat) (c : Rat) (f : Nat → Rat) :
    lsum l (fun i => f i * c) = lsum l f * c := by
  induction l with
  | nil => simp <;> grind
  | cons a l ih => simp [ih] <;> grind

theorem lsum_neg (l : List Nat) (f : Nat → Rat) :
    lsum l (fun i => - f i) = - lsum l f := by
  induction l with
  | nil => simp <;> grind
  | cons a l ih => simp [ih] <;> grind

/-! ### Division facts -/

theorem mul_div_cancel'' {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by grind

theorem le_div_of_mul_le' {a b c : Rat} (hb : 0 < b) (h : b * a ≤ c) : a ≤ c / b := by
  have e : b * (c / b) = c := by grind
  rcases (show a ≤ c / b ∨ c / b < a by grind) with h1 | h1
  · exact h1
  · have := mul_lt_mul_right' h1 hb
    grind

theorem div_le_of_le_mul' {a b c : Rat} (hb : 0 < b) (h : c ≤ b * a) : c / b ≤ a := by
  have e : b * (c / b) = c := by grind
  rcases (show c / b ≤ a ∨ a < c / b by grind) with h1 | h1
  · exact h1
  · have := mul_lt_mul_right' h1 hb
    grind

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  apply le_div_of_mul_le' hb; grind

end RasPipe
