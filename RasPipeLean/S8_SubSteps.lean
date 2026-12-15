import RasPipeLean.S7_Ledger

/-!
# Stage 8. `advanceAll`: the pipe steps fill the routing step and finish

`raspipe.c` lines 2205 to 2243 cut each SWMM routing step into pipe steps:

```c
while (tStep - t > 1.0e-6)
{
    rem = tStep - t;
    dtS = rem;
    r = courantRate();
    if (RasPipeCourant > 0.0)
    {
        if (r > 0.0) dtS = MAX(RasPipeCourant / r, dtMin);
        if (CourantFactor > 0.0 && dtS > MAXMOVINGSTEP && !raspipe_isQuiet())
            dtS = MAXMOVINGSTEP;
        if (dtS >= rem) dtS = rem;
        else if (2.0 * dtS > rem) dtS = 0.5 * rem;
    }
    ...
    t += dtS;
}
```

`pickStep` is that choice. Proved: a pipe step is positive and never runs past
the routing step (`pick_pos_le`); where the floor `dtMin` does not bind, it keeps
the residence-time Courant number `r · dtS` at or below the target
(`pick_courant`); and, whatever the Courant rates turn out to be from one pipe
step to the next, the loop ends within `N + 2` pipe steps when the routing step
is at most `N` times `min(dtMin, 15 s)` (`loop_finishes`). The test
`tStep - t > 1e-6` is floating-point and is modelled as `rem > 0`.
-/

namespace RasPipe

/-- `MAXMOVINGSTEP`, line 191 (seconds). -/
def MAXMOVING : Rat := 15

/-- The choice of one pipe step. `C` is `RASPIPE_COURANT`, `cf` whether
`VARIABLE_STEP` is on, `quiet` the result of `raspipe_isQuiet`. -/
def pickStep (C dtMin : Rat) (cf quiet : Bool) (rem r : Rat) : Rat :=
  if 0 < C then
    let d1 := if 0 < r then (if C / r < dtMin then dtMin else C / r) else rem
    let d2 := if cf = true ∧ MAXMOVING < d1 ∧ quiet = false then MAXMOVING else d1
    if rem ≤ d2 then rem else if rem < 2 * d2 then rem / 2 else d2
  else rem

theorem pick_pos_le (C dtMin : Rat) (cf quiet : Bool) {rem r : Rat} (hrem : 0 < rem)
    (hd : 0 < dtMin) : 0 < pickStep C dtMin cf quiet rem r ∧ pickStep C dtMin cf quiet rem r ≤ rem := by
  unfold pickStep MAXMOVING
  by_cases hC : 0 < C
  · rw [ite_pos' hC]; simp only
    have hd1 : 0 < (if 0 < r then (if C / r < dtMin then dtMin else C / r) else rem) := by
      split
      · split
        · exact hd
        · grind
      · exact hrem
    split <;> split <;> grind
  · rw [ite_neg' hC]; grind

theorem final_le (rem d2 : Rat) (_hrem : 0 < rem) :
    (if rem ≤ d2 then rem else if rem < 2 * d2 then rem / 2 else d2) ≤ d2 := by
  split
  · assumption
  · split <;> grind

/-- **Courant target kept** where the floor does not bind. -/
theorem pick_courant (C dtMin : Rat) (cf quiet : Bool) {rem r : Rat} (hrem : 0 < rem)
    (hC : 0 < C) (hr : 0 < r) (hfloor : dtMin ≤ C / r) :
    r * pickStep C dtMin cf quiet rem r ≤ C := by
  have hle : pickStep C dtMin cf quiet rem r ≤ C / r := by
    unfold pickStep
    rw [ite_pos' hC]; simp only
    rw [ite_pos' hr, ite_neg' (show ¬ (C / r < dtMin) by grind)]
    have h1 := final_le rem (if cf = true ∧ MAXMOVING < C / r ∧ quiet = false then MAXMOVING
      else C / r) hrem
    have h2 : (if cf = true ∧ MAXMOVING < C / r ∧ quiet = false then MAXMOVING else C / r) ≤ C / r := by
      split <;> grind
    grind
  have := mul_le_mul_left' hle (Rat.le_of_lt hr)
  have e : r * (C / r) = C := mul_div_cancel'' (by grind)
  grind

/-- The least progress of a pipe step that does not finish the routing step. -/
def minStep (dtMin : Rat) : Rat := if dtMin < MAXMOVING then dtMin else MAXMOVING

theorem minStep_pos {dtMin : Rat} (hd : 0 < dtMin) : 0 < minStep dtMin := by
  unfold minStep MAXMOVING; split <;> grind

/-- A step either finishes the routing step or advances at least
`min(rem/2, min(dtMin, 15))`; and if what is left is at most `min(dtMin, 15)`
it finishes. -/
theorem pick_progress (C dtMin : Rat) (cf quiet : Bool) {rem r : Rat} (_hrem : 0 < rem)
    (_hd : 0 < dtMin) :
    (rem ≤ minStep dtMin → pickStep C dtMin cf quiet rem r = rem) ∧
    (pickStep C dtMin cf quiet rem r = rem ∨
      (rem / 2 ≤ pickStep C dtMin cf quiet rem r ∨ minStep dtMin ≤ pickStep C dtMin cf quiet rem r)) := by
  unfold pickStep minStep MAXMOVING
  by_cases hC : 0 < C
  · rw [ite_pos' hC]; simp only
    by_cases hr : 0 < r
    · rw [ite_pos' hr]
      constructor
      · intro h
        split <;> split <;> split <;> grind
      · split <;> split <;> split <;> grind
    · rw [ite_neg' hr]
      constructor
      · intro h; split <;> split <;> grind
      · split <;> split <;> grind
  · rw [ite_neg' hC]; exact ⟨fun _ => rfl, Or.inl rfl⟩

/-- What is left of the routing step after `k` pipe steps, for any sequence of
Courant rates `rs` and quiet flags `qs`. -/
def remAfter (C dtMin : Rat) (cf : Bool) (qs : Nat → Bool) (rs : Nat → Rat) (T : Rat) : Nat → Rat
  | 0 => T
  | k+1 => let rem := remAfter C dtMin cf qs rs T k
           if 0 < rem then rem - pickStep C dtMin cf (qs k) rem (rs k) else rem

theorem remAfter_nonneg (C dtMin : Rat) (cf : Bool) (qs : Nat → Bool) (rs : Nat → Rat) (T : Rat)
    (hT : 0 ≤ T) (hd : 0 < dtMin) : ∀ k, 0 ≤ remAfter C dtMin cf qs rs T k := by
  intro k
  induction k with
  | zero => exact hT
  | succ k ih =>
    simp only [remAfter]
    split
    · have := (pick_pos_le C dtMin cf (qs k) (r := rs k) (by assumption) hd).2; grind
    · exact ih

theorem remAfter_zero_stays (C dtMin : Rat) (cf : Bool) (qs : Nat → Bool) (rs : Nat → Rat) (T : Rat)
    {k : Nat} (h : remAfter C dtMin cf qs rs T k = 0) :
    ∀ j, remAfter C dtMin cf qs rs T (k + j) = 0 := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    show remAfter C dtMin cf qs rs T (k + j + 1) = 0
    simp only [remAfter]
    rw [ih]; simp

/-- **The loop finishes.** If the routing step is at most `N · min(dtMin, 15)`,
nothing is left after `N + 2` pipe steps, whatever the Courant rates. -/
theorem loop_finishes (C dtMin : Rat) (cf : Bool) (qs : Nat → Bool) (rs : Nat → Rat) (T : Rat)
    (hT : 0 ≤ T) (hd : 0 < dtMin) : ∀ (N k : Nat),
    remAfter C dtMin cf qs rs T k ≤ (N : Rat) * minStep dtMin →
    remAfter C dtMin cf qs rs T (k + N + 2) = 0 := by
  have hm := minStep_pos hd
  -- one step from at most m finishes
  have fin1 : ∀ k, remAfter C dtMin cf qs rs T k ≤ minStep dtMin →
      remAfter C dtMin cf qs rs T (k + 1) = 0 := by
    intro k hk
    simp only [remAfter]
    split
    · rename_i hpos
      rw [(pick_progress C dtMin cf (qs k) (r := rs k) hpos hd).1 hk]; grind
    · have := remAfter_nonneg C dtMin cf qs rs T hT hd k; grind
  -- two steps from at most 2m finish
  have fin2 : ∀ k, remAfter C dtMin cf qs rs T k ≤ 2 * minStep dtMin →
      remAfter C dtMin cf qs rs T (k + 2) = 0 := by
    intro k hk
    by_cases hpos : 0 < remAfter C dtMin cf qs rs T k
    · have p := (pick_progress C dtMin cf (qs k) (r := rs k) hpos hd).2
      have h1 : remAfter C dtMin cf qs rs T (k + 1) ≤ minStep dtMin := by
        simp only [remAfter]; rw [ite_pos' hpos]
        rcases p with p | p | p <;> grind
      exact fin1 (k + 1) h1
    · have h0 : remAfter C dtMin cf qs rs T k = 0 := by
        have := remAfter_nonneg C dtMin cf qs rs T hT hd k; grind
      exact remAfter_zero_stays C dtMin cf qs rs T h0 2
  intro N
  induction N with
  | zero =>
    intro k hk
    have h0 : remAfter C dtMin cf qs rs T k = 0 := by
      have := remAfter_nonneg C dtMin cf qs rs T hT hd k; grind
    have := remAfter_zero_stays C dtMin cf qs rs T h0 2
    simpa using this
  | succ N ih =>
    intro k hk
    by_cases h2 : remAfter C dtMin cf qs rs T k ≤ 2 * minStep dtMin
    · have h := fin2 k h2
      have := remAfter_zero_stays C dtMin cf qs rs T h (N + 1)
      have e : k + 2 + (N + 1) = k + (N + 1) + 2 := by omega
      rw [e] at this; exact this
    · have hpos : 0 < remAfter C dtMin cf qs rs T k := by grind
      have p := (pick_progress C dtMin cf (qs k) (r := rs k) hpos hd).2
      have hstep : remAfter C dtMin cf qs rs T (k + 1) ≤ (N : Rat) * minStep dtMin := by
        simp only [remAfter]; rw [ite_pos' hpos]
        have hpl := (pick_pos_le C dtMin cf (qs k) (r := rs k) hpos hd).2
        rcases p with p | p | p
        · grind
        · grind
        · have : (↑(N + 1) : Rat) * minStep dtMin = N * minStep dtMin + minStep dtMin := by
            push_cast; grind
          grind
      have := ih (k + 1) hstep
      have e : k + 1 + N + 2 = k + (N + 1) + 2 := by omega
      rw [e] at this; exact this

end RasPipe
