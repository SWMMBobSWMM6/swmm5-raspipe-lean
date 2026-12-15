import RasPipeLean.Ramp

/-!
# Stage 1. `tabSplit` and `cellV`: the volume tables as the code builds them

`raspipe.c` lines 321 to 372. A cell table holds `n` break points `e[k]` with
volumes `v[k]`, and a slope `tail` above the last point. `tabSplit` first makes
the volumes nondecreasing (line 325), then forms the slope on each interval,
splits every change of slope into a rise (added to `t1`) or a fall (added to
`t2`), and integrates `t1`, `t2` into `v1`, `v2`:

```c
for (k = 1; k < n; k++) if (t->v[k] < t->v[k-1]) t->v[k] = t->v[k-1];
for (k = 0; k < n; k++)
{
    slope = (k < n - 1) ? (t->v[k+1] - t->v[k]) / (t->e[k+1] - t->e[k]) : tail;
    d = slope - prev;
    if (d > 0.0) up += d; else dn -= d;
    t->t1[k] = up;
    t->t2[k] = dn;
    prev = slope;
}
...
t->v1[k+1] = t->v1[k] + t->t1[k] * d;
t->v2[k+1] = t->v2[k] + t->t2[k] * d;
```

and `cellV` returns `v1[k] - v2[k] + (t1[k] - t2[k]) * (x - e[k])` on the
interval `k` that `tabFind` picks, and 0 below the first point.

Each loop is modelled by a recursive function, step for step. The theorems:
`t1 - t2` is the slope; `t1`, `t2` are nonnegative and never fall; `v1 - v2`
reproduces the (repaired) table at every break point; `cellV` is the linear
interpolation of the table; and the code's arrays are exactly the ramp sums of
hecras1d-lean (`code_vol_eq_ramps`, `code_v1_eq_ramps`, `code_v2_eq_ramps`),
so the volume never falls and `V1`, `V2` are convex with slopes `t1`, `t2`.
-/

namespace RasPipe

/-- The inputs of `tabSplit`: break points, volumes, tail slope. -/
structure RawTab where
  n : Nat
  e : Nat → Rat
  v : Nat → Rat
  tail : Rat

namespace RawTab

/-- Line 325, the repair loop: each volume is raised to the one before it. -/
def vfix (t : RawTab) : Nat → Rat
  | 0 => t.v 0
  | k+1 => if t.v (k+1) < vfix t k then vfix t k else t.v (k+1)

/-- Line 328: the slope on `[e k, e (k+1))`, and `tail` from the last point. -/
def slope (t : RawTab) (k : Nat) : Rat :=
  if k + 1 < t.n then (t.vfix (k+1) - t.vfix k) / (t.e (k+1) - t.e k) else t.tail

/-- Line 329: the change of slope at break point `k` (`prev` starts at 0). -/
def dlt (t : RawTab) : Nat → Rat
  | 0 => t.slope 0
  | k+1 => t.slope (k+1) - t.slope k

/-- The rise part of a change, `max(d, 0)` as line 330 splits it. -/
def pos (d : Rat) : Rat := if d > 0 then d else 0
/-- The fall part, `max(-d, 0)`. -/
def neg (d : Rat) : Rat := if d > 0 then 0 else -d

/-- `t1[k]`: the running sum of rises (line 331). -/
def t1 (t : RawTab) : Nat → Rat
  | 0 => pos (t.dlt 0)
  | k+1 => t1 t k + pos (t.dlt (k+1))

/-- `t2[k]`: the running sum of falls (line 332). -/
def t2 (t : RawTab) : Nat → Rat
  | 0 => neg (t.dlt 0)
  | k+1 => t2 t k + neg (t.dlt (k+1))

/-- `v1[k]` (lines 337 and 342). -/
def v1 (t : RawTab) : Nat → Rat
  | 0 => t.vfix 0
  | k+1 => v1 t k + t.t1 k * (t.e (k+1) - t.e k)

/-- `v2[k]` (lines 338 and 343). -/
def v2 (t : RawTab) : Nat → Rat
  | 0 => 0
  | k+1 => v2 t k + t.t2 k * (t.e (k+1) - t.e k)

/-- Line 371: the volume on interval `k`. -/
def cellVAt (t : RawTab) (k : Nat) (x : Rat) : Rat :=
  t.v1 k - t.v2 k + (t.t1 k - t.t2 k) * (x - t.e k)

/-- `x` lies on interval `k`, the one `tabFind` must return. -/
def Valid (t : RawTab) (k : Nat) (x : Rat) : Prop :=
  k < t.n ∧ t.e k ≤ x ∧ (k + 1 = t.n ∨ x < t.e (k+1))

/-- A table the code can build: at least one point, points strictly
increasing, a tail slope that is not negative. -/
structure Good (t : RawTab) : Prop where
  npos : 0 < t.n
  inc : ∀ i j, i < j → j < t.n → t.e i < t.e j
  tail_nonneg : 0 ≤ t.tail

/-! ### The repair loop -/

theorem vfix_ge (t : RawTab) (k : Nat) : t.v k ≤ t.vfix k := by
  cases k with
  | zero => simp [vfix]
  | succ k => unfold vfix; split <;> grind

theorem vfix_succ (t : RawTab) (k : Nat) : t.vfix k ≤ t.vfix (k+1) := by
  show t.vfix k ≤ (if t.v (k+1) < t.vfix k then t.vfix k else t.v (k+1))
  split <;> grind

/-- After line 325 the volumes never fall. -/
theorem vfix_mono (t : RawTab) {i j : Nat} (h : i ≤ j) : t.vfix i ≤ t.vfix j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Rat.le_refl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j+1) with h1 | h1
    · have := ih (by omega); have := vfix_succ t j; grind
    · have : i = j + 1 := by omega
      subst this; grind

/-- The repair changes nothing in a table that is already nondecreasing. -/
theorem vfix_of_mono (t : RawTab) (hm : ∀ k, t.v k ≤ t.v (k+1)) (k : Nat) :
    t.vfix k = t.v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (if t.v (k+1) < t.vfix k then t.vfix k else t.v (k+1)) = t.v (k+1)
    have := hm k
    split <;> grind

/-! ### Slopes and the split -/

theorem gap_pos (t : RawTab) (h : t.Good) {k : Nat} (hk : k + 1 < t.n) :
    0 < t.e (k+1) - t.e k := by
  have := h.inc k (k+1) (by omega) hk; grind

theorem slope_nonneg (t : RawTab) (h : t.Good) (k : Nat) : 0 ≤ t.slope k := by
  unfold slope
  split
  · rename_i hk
    exact div_nonneg' (by have := vfix_succ t k; grind) (t.gap_pos h hk)
  · exact h.tail_nonneg

theorem pos_sub_neg (d : Rat) : pos d - neg d = d := by
  unfold pos neg; split <;> grind

theorem pos_nonneg (d : Rat) : 0 ≤ pos d := by unfold pos; split <;> grind
theorem neg_nonneg (d : Rat) : 0 ≤ neg d := by unfold neg; split <;> grind

/-- `t1[k] - t2[k]` is the slope on interval `k`: the split loses nothing. -/
theorem t1_sub_t2 (t : RawTab) (k : Nat) : t.t1 k - t.t2 k = t.slope k := by
  induction k with
  | zero => simp only [t1, t2, dlt]; exact pos_sub_neg _
  | succ k ih =>
    simp only [t1, t2, dlt]
    have := pos_sub_neg (t.slope (k+1) - t.slope k)
    grind

theorem t1_nonneg (t : RawTab) (k : Nat) : 0 ≤ t.t1 k := by
  induction k with
  | zero => exact pos_nonneg _
  | succ k ih => simp only [t1]; have := pos_nonneg (t.dlt (k+1)); grind

theorem t2_nonneg (t : RawTab) (k : Nat) : 0 ≤ t.t2 k := by
  induction k with
  | zero => exact neg_nonneg _
  | succ k ih => simp only [t2]; have := neg_nonneg (t.dlt (k+1)); grind

/-- The rises never decrease from one point to the next. -/
theorem t1_succ (t : RawTab) (k : Nat) : t.t1 k ≤ t.t1 (k+1) := by
  simp only [t1]; have := pos_nonneg (t.dlt (k+1)); grind

theorem t2_succ (t : RawTab) (k : Nat) : t.t2 k ≤ t.t2 (k+1) := by
  simp only [t2]; have := neg_nonneg (t.dlt (k+1)); grind

/-- Where the slope is not negative, the falls so far never exceed the
rises so far, so the nested Newton divisor `t1 - t2` is at least 0. -/
theorem t2_le_t1 (t : RawTab) (h : t.Good) (k : Nat) : t.t2 k ≤ t.t1 k := by
  have := t.t1_sub_t2 k; have := t.slope_nonneg h k; grind

/-! ### Integration -/

/-- `v1[k] - v2[k]` is the repaired table volume at every break point. -/
theorem v1_sub_v2 (t : RawTab) (h : t.Good) : ∀ k, k < t.n → t.v1 k - t.v2 k = t.vfix k := by
  intro k
  induction k with
  | zero => intro _; simp [v1, v2]; grind
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    simp only [v1, v2]
    have hs := t.t1_sub_t2 k
    have hg := t.gap_pos h hk
    have hsl : t.slope k * (t.e (k+1) - t.e k) = t.vfix (k+1) - t.vfix k := by
      unfold slope; rw [ite_pos' hk]
      have : t.e (k+1) - t.e k ≠ 0 := by grind
      grind
    grind

/-- `cellV` on interval `k` is the line through the table point at `e k`
with the interval's slope. -/
theorem cellVAt_eq (t : RawTab) (h : t.Good) {k : Nat} (hk : k < t.n) (x : Rat) :
    t.cellVAt k x = t.vfix k + t.slope k * (x - t.e k) := by
  unfold cellVAt; rw [t.v1_sub_v2 h k hk, t.t1_sub_t2]

/-- So `cellV` meets the table at the far end of each interval: the volume
is continuous across every break point. -/
theorem cellVAt_end (t : RawTab) (h : t.Good) {k : Nat} (hk : k + 1 < t.n) :
    t.cellVAt k (t.e (k+1)) = t.vfix (k+1) := by
  rw [t.cellVAt_eq h (by omega)]
  unfold slope; rw [ite_pos' hk]
  have : t.e (k+1) - t.e k ≠ 0 := by have := t.gap_pos h hk; grind
  grind

/-! ### The code's arrays are ramp sums -/

/-- Prefix sums of a weight sequence, the way the code's `up` and `dn` run. -/
def psum (w : Nat → Rat) : Nat → Rat
  | 0 => w 0
  | k+1 => psum w k + w (k+1)

/-- The code's integration of a running slope. -/
def acc (e w : Nat → Rat) (a0 : Rat) : Nat → Rat
  | 0 => a0
  | k+1 => acc e w a0 k + psum w k * (e (k+1) - e k)

theorem psum_eq_lsum (w : Nat → Rat) (k : Nat) :
    psum w k = lsum (List.range (k+1)) w := by
  induction k with
  | zero => simp [psum, List.range_succ, lsum]; grind
  | succ k ih =>
    rw [List.range_succ, lsum_append]; simp [psum, ih]; grind

/-- Algebra, for every `x`: the code's line on interval `k` equals the sum of
the first `k+1` ramps taken as straight lines. -/
theorem acc_line (e w : Nat → Rat) (a0 : Rat) (k : Nat) (x : Rat) :
    acc e w a0 k + psum w k * (x - e k) =
    a0 + lsum (List.range (k+1)) (fun j => w j * (x - e j)) := by
  induction k with
  | zero => simp [acc, psum, List.range_succ, lsum]; grind
  | succ k ih =>
    rw [List.range_succ, lsum_append]
    simp only [acc, psum, lsum]
    grind

theorem lsum_range_trunc (f : Nat → Rat) (k : Nat) : ∀ n, k < n →
    lsum (List.range n) (fun j => if j ≤ k then f j else 0) = lsum (List.range (k+1)) f := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    rw [List.range_succ, lsum_append]
    by_cases hm : m ≤ k
    · have hk : k = m := by omega
      subst hk
      have h1 : lsum (List.range k) (fun j => if j ≤ k then f j else 0) =
          lsum (List.range k) f := by
        apply lsum_congr; intro j hj
        have := List.mem_range.mp hj
        rw [ite_pos' (by omega)]
      rw [h1, List.range_succ (n := k), lsum_append]; simp [lsum]
    · rw [ih (by omega)]; simp [lsum, hm]; grind

/-- On interval `k` of a sorted table, the ramps past `k` are still zero and
the ramps up to `k` are straight lines. -/
theorem rsum_on_interval (e w : Nat → Rat) (n k : Nat) (x : Rat)
    (hinc : ∀ i j, i < j → j < n → e i < e j) (hk : k < n) (hx : e k ≤ x)
    (hx2 : k + 1 = n ∨ x ≤ e (k+1)) :
    rsum n w e x = lsum (List.range (k+1)) (fun j => w j * (x - e j)) := by
  unfold rsum
  rw [← lsum_range_trunc _ k n hk]
  apply lsum_congr; intro j hj
  have hj' := List.mem_range.mp hj
  by_cases hjk : j ≤ k
  · rw [ite_pos' hjk]
    have : e j ≤ e k := by
      rcases Nat.lt_or_ge j k with h1 | h1
      · exact Rat.le_of_lt (hinc j k h1 hk)
      · have : j = k := by omega
        subst this; exact Rat.le_refl
    rw [ramp_of_nonneg (by grind)]
  · rw [ite_neg' hjk]
    rcases hx2 with h1 | h1
    · omega
    · have : e (k+1) ≤ e j := by
        rcases Nat.lt_or_ge (k+1) j with h2 | h2
        · exact Rat.le_of_lt (hinc (k+1) j h2 hj')
        · have : j = k + 1 := by omega
          subst this; exact Rat.le_refl
      rw [ramp_of_nonpos (by grind)]; grind

/-- On interval `k` (left end included, right end excluded) the step sum is
the running slope. -/
theorem ssum_on_interval (e w : Nat → Rat) (n k : Nat) (x : Rat)
    (hinc : ∀ i j, i < j → j < n → e i < e j) (hk : k < n) (hx : e k ≤ x)
    (hx2 : k + 1 = n ∨ x < e (k+1)) :
    ssum n w e x = psum w k := by
  rw [psum_eq_lsum]
  unfold ssum
  rw [← lsum_range_trunc _ k n hk]
  apply lsum_congr; intro j hj
  have hj' := List.mem_range.mp hj
  by_cases hjk : j ≤ k
  · rw [ite_pos' hjk]
    have : e j ≤ e k := by
      rcases Nat.lt_or_ge j k with h1 | h1
      · exact Rat.le_of_lt (hinc j k h1 hk)
      · have : j = k := by omega
        subst this; exact Rat.le_refl
    rw [step_of_nonneg (by grind)]; grind
  · rw [ite_neg' hjk]
    rcases hx2 with h1 | h1
    · omega
    · have : e (k+1) ≤ e j := by
        rcases Nat.lt_or_ge (k+1) j with h2 | h2
        · exact Rat.le_of_lt (hinc (k+1) j h2 hj')
        · have : j = k + 1 := by omega
          subst this; exact Rat.le_refl
      rw [step_of_neg (by grind)]; grind

/-- The rise and fall weights at each break point. -/
def up (t : RawTab) (j : Nat) : Rat := pos (t.dlt j)
def dn (t : RawTab) (j : Nat) : Rat := neg (t.dlt j)

theorem t1_eq_psum (t : RawTab) (k : Nat) : t.t1 k = psum t.up k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [t1, psum, ih]; rfl

theorem t2_eq_psum (t : RawTab) (k : Nat) : t.t2 k = psum t.dn k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [t2, psum, ih]; rfl

theorem v1_eq_acc (t : RawTab) (k : Nat) : t.v1 k = acc t.e t.up (t.vfix 0) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [v1, acc, ih, t1_eq_psum]

theorem v2_eq_acc (t : RawTab) (k : Nat) : t.v2 k = acc t.e t.dn 0 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [v2, acc, ih, t2_eq_psum]

/-- **Bridge for V1.** On interval `k`, the code's `v1[k] + t1[k](x - e[k])`
is `v[0]` plus the ramp sum of the rises. -/
theorem code_v1_eq_ramps (t : RawTab) (h : t.Good) {k : Nat} {x : Rat} (hv : t.Valid k x) :
    t.v1 k + t.t1 k * (x - t.e k) = t.vfix 0 + rsum t.n t.up t.e x := by
  obtain ⟨hk, hx, hx2⟩ := hv
  rw [v1_eq_acc, t1_eq_psum, acc_line,
      rsum_on_interval t.e t.up t.n k x h.inc hk hx (by rcases hx2 with h1 | h1 <;> grind)]

/-- **Bridge for V2.** The code's `v2[k] + t2[k](x - e[k])` is the ramp sum of
the falls. -/
theorem code_v2_eq_ramps (t : RawTab) (h : t.Good) {k : Nat} {x : Rat} (hv : t.Valid k x) :
    t.v2 k + t.t2 k * (x - t.e k) = rsum t.n t.dn t.e x := by
  obtain ⟨hk, hx, hx2⟩ := hv
  rw [v2_eq_acc, t2_eq_psum, acc_line,
      rsum_on_interval t.e t.dn t.n k x h.inc hk hx (by rcases hx2 with h1 | h1 <;> grind)]
  grind

/-- `dlt = up - dn` at every point. -/
theorem dlt_split (t : RawTab) (j : Nat) : t.dlt j = t.up j - t.dn j := by
  unfold up dn; have := pos_sub_neg (t.dlt j); grind

theorem psum_sub (a b c : Nat → Rat) (h : ∀ j, a j = b j - c j) (k : Nat) :
    psum a k = psum b k - psum c k := by
  induction k with
  | zero => simp only [psum]; exact h 0
  | succ k ih => simp only [psum]; rw [ih, h]; grind

/-- **Bridge for V.** `cellV` on interval `k` is `v[0]` plus the ramp sum of
the slope changes, `v[0] + Σ_j dlt_j max(x - e_j, 0)`. -/
theorem code_vol_eq_ramps (t : RawTab) (h : t.Good) {k : Nat} {x : Rat} (hv : t.Valid k x) :
    t.cellVAt k x = t.vfix 0 + rsum t.n t.dlt t.e x := by
  have h1 := t.code_v1_eq_ramps h hv
  have h2 := t.code_v2_eq_ramps h hv
  have h3 : rsum t.n t.dlt t.e x = rsum t.n t.up t.e x - rsum t.n t.dn t.e x := by
    unfold rsum; rw [← lsum_sub]; apply lsum_congr; intro j _
    rw [dlt_split]; grind
  unfold cellVAt; grind

/-- And the plan area the solver reads on interval `k` is the step sum. -/
theorem code_area_eq_steps (t : RawTab) (h : t.Good) {k : Nat} {x : Rat} (hv : t.Valid k x) :
    t.t1 k - t.t2 k = ssum t.n t.dlt t.e x ∧ t.t1 k = ssum t.n t.up t.e x ∧
    t.t2 k = ssum t.n t.dn t.e x := by
  obtain ⟨hk, hx, hx2⟩ := hv
  have a := ssum_on_interval t.e t.dlt t.n k x h.inc hk hx hx2
  have b := ssum_on_interval t.e t.up t.n k x h.inc hk hx hx2
  have c := ssum_on_interval t.e t.dn t.n k x h.inc hk hx hx2
  have d : psum t.dlt k = psum t.up k - psum t.dn k := psum_sub _ _ _ t.dlt_split k
  refine ⟨?_, ?_, ?_⟩
  · rw [a, d, ← t1_eq_psum, ← t2_eq_psum]
  · rw [b, t1_eq_psum]
  · rw [c, t2_eq_psum]

end RawTab
end RasPipe
