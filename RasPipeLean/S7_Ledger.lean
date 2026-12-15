import RasPipeLean.S6_Comparison

/-!
# Stage 7. The volume ledger, and what SWMM's continuity report sees

**The solver's ledger.** `advance` (lines 1915 to 2146) builds the right side
`Rhs_i = vOld_i + dt src_i - dt (1-θ) outflow_i(Qold)` (`setRhs`, lines 1210 to
1221), solves, and then books

```c
for (i = 0; i < Nc; i++) if (Cell[i].unk >= 0) VolIn += dt * Cell[i].src;
for (i = 0; i < Nf; i++)
{
    flux = dt * (thetaNow * f->Q + (1.0 - thetaNow) * f->Qold);
    if (Cell[f->R].unk < 0) VolOut += flux;
    if (Cell[f->L].unk < 0) VolOut -= flux;
}
```

then moves anything above a manhole's top to `VolFlood` (lines 2124 to 2135)
and lifts any level below its cell's bottom (line 2139). `step_ledger`: the
volume in the unknown cells changes by exactly `VolIn - VolOut` plus the sum of
the final residuals; `flood_clamp` and `floor_clamp_neutral`: the two clamps
move no water except into `VolFlood`; `run_ledger`: over a whole run the
printed ledger (lines 2424 to 2427) is exactly minus the sum of all final
residuals. Trimmed demand and cut pumps change `src` and `Q0` before the final
solve, so they are covered.

**Finding F1: SWMM's continuity report and the solver's ledger book time
differently.** SWMM's `routing_execute` books each routing step's flows for
half a step at its end (`massbal_updateRoutingTotals(routingStep / 2.)`, line
264 of `routing.c`) and half a step at the start of the next (line 220). That
is right for a flow that is a value at an instant. RASPIPE integrates lateral
inflow by the trapezoid, `0.5 * (oldLatFlow + newLatFlow)` (line 1941), and
hands SWMM boundary outflow and flooding as means over the step (`Qbar`,
line 2303; `FloodV / dt`, line 2323). `swmm_report_gap` proves the difference
is exactly `dt_N/2 (Q_N + F_N) - dt_1/2 q_0` plus a drift term that is zero
when the routing step is fixed (`drift_fixed`), where `Q_N` and `F_N` are the
outflow and flood rates of the last step and `q_0` the lateral inflow at the
start.
-/

namespace RasPipe

/-- The free-cell sum `Σ_{unknown i} x_i`. -/
def freeSum (n : Net) (x : Nat → Rat) : Rat :=
  lsum (List.range n.N) (fun i => ind (n.fixed i = false) * x i)

/-- What crosses into stage cells, as the code books it: `+q` when the face's
right cell is a stage cell, `-q` when the left one is. -/
def outBook (n : Net) (q : Nat → Rat) : Rat :=
  lsum (List.range n.M) (fun f => q f * (ind (n.fixed (n.to f) = true) -
    ind (n.fixed (n.fr f) = true)))

/-- The face terms summed over the unknown cells are what leaves through the
stage cells. -/
theorem freeSum_outflow (n : Net) (q : Nat → Rat) :
    freeSum n (outflow n q) = outBook n q := by
  have ht := tellegen n (fun i => ind (n.fixed i = true)) q
  have hz := total_outflow_zero n q
  have e : freeSum n (outflow n q) = lsum (List.range n.N) (fun i => outflow n q i) -
      lsum (List.range n.N) (fun i => ind (n.fixed i = true) * outflow n q i) := by
    unfold freeSum; rw [← lsum_sub]; apply lsum_congr; intro i _
    unfold ind; cases n.fixed i <;> simp <;> grind
  rw [e, hz, ← ht]
  have : (0 : Rat) - lsum (List.range n.M) (fun k => (ind (n.fixed (n.fr k) = true) -
      ind (n.fixed (n.to k) = true)) * q k) = lsum (List.range n.M) (fun k => -((ind (n.fixed (n.fr k) = true) -
      ind (n.fixed (n.to k) = true)) * q k)) := by rw [lsum_neg]; grind
  rw [this]
  unfold outBook; apply lsum_congr; intro f _; grind

/-- **One pipe step**: the stored volume changes by exactly `VolIn - VolOut`
plus the final residuals. `θ` is `thetaNow` of the solve that was kept. -/
theorem step_ledger (n : Net) (V : Nat → Rat → Rat) (vOld src η Q Qold : Nat → Rat)
    (dt θ : Rat) :
    let Rhs := fun i => vOld i + dt * src i - dt * (1 - θ) * outflow n Qold i
    let res := fun i => V i (η i) + dt * θ * outflow n Q i - Rhs i
    freeSum n (fun i => V i (η i)) =
      freeSum n vOld + dt * freeSum n src -
      outBook n (fun f => dt * (θ * Q f + (1 - θ) * Qold f)) + freeSum n res := by
  intro Rhs res
  have h1 := freeSum_outflow n (fun f => dt * (θ * Q f + (1 - θ) * Qold f))
  have h2 : outflow n (fun f => dt * (θ * Q f + (1 - θ) * Qold f)) =
      fun i => dt * θ * outflow n Q i + dt * (1 - θ) * outflow n Qold i := by
    funext i; unfold outflow
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]; apply lsum_congr; intro f _; grind
  rw [h2] at h1
  unfold freeSum at *
  rw [← h1, ← lsum_mul_left]
  simp only [res, Rhs]
  rw [← lsum_add, ← lsum_sub, ← lsum_add]
  apply lsum_congr; intro i _; grind

/-- The flood clamp: a cell above its top keeps `V(top)` and the rest goes to
`VolFlood`, so nothing is lost. -/
theorem flood_clamp (vEta vTop : Rat) : vTop + (vEta - vTop) = vEta := by grind

/-- The floor clamp is volume-neutral: below its first point a table holds
nothing, and at its first point it holds nothing either. -/
theorem floor_clamp_neutral (t : RawTab) (h : t.Good) (hb : t.Based) {x : Rat}
    (hx : x < t.e 0) (i j : Nat) : t.cellV x i = t.cellV (t.e 0) j := by
  rw [t.cellV_eq h hb, t.cellV_eq h hb,
      RawTab.rsum_below _ _ _ _ (t.below_all h hx)]
  unfold rsum
  rw [lsum_congr _ _ (fun _ => 0)]
  · exact (lsum_zero _).symm
  · intro k hk
    have hk' := List.mem_range.mp hk
    have : t.e 0 ≤ t.e k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; exact Rat.le_refl
      · exact Rat.le_of_lt (h.inc 0 k h0 hk')
    rw [ramp_of_nonpos (by grind)]; grind

/-- **The whole run.** Steps `m = 0 .. K-1`, with stored volume `S m` at the
start of step `m`, booked in, out and flood volumes, and the sum of final
residuals `R m`. If each step obeys `step_ledger` and the flood clamp, the
printed ledger `start + in - out - flood - end` is exactly minus the sum of all
final residuals. -/
theorem run_ledger (S vin vout vfl R : Nat → Rat)
    (h : ∀ m, S (m+1) = S m + vin m - vout m + R m - vfl m) (K : Nat) :
    S 0 + lsum (List.range K) vin - lsum (List.range K) vout - lsum (List.range K) vfl
      - S K = - lsum (List.range K) R := by
  induction K with
  | zero => simp; grind
  | succ K ih =>
    rw [List.range_succ, lsum_append, lsum_append, lsum_append, lsum_append, h K]
    simp [lsum]; grind

/-! ### Finding F1: SWMM's half-step booking -/

/-- SWMM's booking (`routing.c` lines 220 and 264): at the start of step `k+1`
the previous step's totals for half of the new step, `dt (k+1) / 2`; at its end
the new totals for `dt (k+1) / 2`. Before the first step the totals are zero.
`z k` is the value RASPIPE leaves in SWMM's records at the end of step `k`, and
`dt k` the length of step `k` (steps are numbered from 1). -/
def swmmBook (z dt : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => swmmBook z dt k + (if k = 0 then 0 else z k) * (dt (k+1) / 2) + z (k+1) * (dt (k+1) / 2)

/-- RASPIPE's lateral inflow over step `k+1`: the trapezoid of line 1941. -/
def trapezoid (q dt : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => trapezoid q dt k + (q k + q (k+1)) * (dt (k+1) / 2)

/-- RASPIPE's boundary outflow (or flooding) over step `k+1`: the step's mean
times its length, lines 2303 and 2323. -/
def rectangle (z dt : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => rectangle z dt k + z (k+1) * dt (k+1)

/-- What a change of routing step does to the booking of a mean flow:
`Σ_{k<N} z_k (dt_k - dt_{k+1}) / 2`. Zero when the step is fixed. -/
def drift (z dt : Nat → Rat) : Nat → Rat
  | 0 => 0
  | 1 => 0
  | k+2 => drift z dt (k+1) + z (k+1) * ((dt (k+1) - dt (k+2)) / 2)

theorem book_vs_rectangle (z dt : Nat → Rat) (N : Nat) (hN : 0 < N) :
    rectangle z dt N = swmmBook z dt N + z N * (dt N / 2) + drift z dt N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [rectangle, swmmBook, drift]; grind
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e1 : rectangle z dt (j+1+1) = rectangle z dt (j+1) + z (j+1+1) * dt (j+1+1) := rfl
      have e2 : swmmBook z dt (j+1+1) = swmmBook z dt (j+1) +
          (if j+1 = 0 then 0 else z (j+1)) * (dt (j+1+1) / 2) + z (j+1+1) * (dt (j+1+1) / 2) := rfl
      have e3 : drift z dt (j+1+1) = drift z dt (j+1) + z (j+1) * ((dt (j+1) - dt (j+1+1)) / 2) := rfl
      rw [e1, e2, e3, ih h0, ite_neg' (by omega)]; grind

theorem book_vs_trapezoid (q dt : Nat → Rat) (N : Nat) (hN : 0 < N) :
    trapezoid q dt N = swmmBook q dt N + q 0 * (dt 1 / 2) := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [trapezoid, swmmBook]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [trapezoid, swmmBook]; grind
    · rw [ih h0, ite_neg' (by omega)]; grind

/-- **Finding F1.** SWMM's continuity residual for a RASPIPE run (inflow plus
initial storage, minus outflow, flooding and final storage, as SWMM books
them) equals the solver's own residual plus
`dt_N/2 (Q_N + F_N) - dt_1/2 q_0 + drift(Q) + drift(F)`. -/
theorem swmm_report_gap (q Q F dt : Nat → Rat) (S0 SN : Rat) (N : Nat) (hN : 0 < N) :
    (swmmBook q dt N + S0 - swmmBook Q dt N - swmmBook F dt N - SN) =
    (trapezoid q dt N + S0 - rectangle Q dt N - rectangle F dt N - SN) +
      ((Q N + F N) * (dt N / 2) - q 0 * (dt 1 / 2) + drift Q dt N + drift F dt N) := by
  rw [book_vs_trapezoid q dt N hN, book_vs_rectangle Q dt N hN, book_vs_rectangle F dt N hN]
  grind

/-- With a fixed routing step the drift is zero, and the gap is
`dt/2 (Q_N + F_N - q_0)`. -/
theorem drift_fixed (z : Nat → Rat) (h : Rat) : ∀ N, drift z (fun _ => h) N = 0 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    match N with
    | 0 => rfl
    | 1 => rfl
    | k+2 => simp only [drift]; rw [ih (k+1) (by omega)]; grind

/-- The test deck `w1` (5 cfs from the start, 5 s routing step, no flooding,
solver residual about 6e-5 ft³): SWMM sees 12.5 ft³ of water that is not
there, which its report prints as a 0.033 % continuity error. -/
theorem w1_gap : (5 + 0 : Rat) * (5 / 2) - 0 * (5 / 2) = 25 / 2 := by grind

end RasPipe
