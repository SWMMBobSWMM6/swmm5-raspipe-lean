# swmm5-raspipe-lean

[![Lean proofs](https://github.com/SWMMBobSWMM6/swmm5-raspipe-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/SWMMBobSWMM6/swmm5-raspipe-lean/actions/workflows/lean.yml)

Lean 4 proofs about the code of **SWMM5 RASPIPE** ([swmm5-raspipe](https://github.com/SWMMBobSWMM6/swmm5-raspipe), engine 1.3, build `239a0d3a930f`): the semi-implicit pipe solver in `src/solver/raspipe.c`, the fork's port of the HEC-RAS pipe network method into EPA SWMM 5.2.4. The companion project [hecras1d-lean](https://github.com/SWMMBobSWMM6/hecras1d-lean) proves the method as HEC publishes it; this one models the C functions themselves, loop by loop, and checks the models against the compiled C.
Core Lean only, no Mathlib: 12 files, 174 theorems and lemmas, about 2,700 lines. A clean build takes about 8 seconds and gives no warnings.
No `sorry`. No axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). `Audit.lean` prints them for 60 main theorems.

## Build

```
lake build                       # toolchain pinned in lean-toolchain (leanprover/lean4:v4.37.0-rc2)
lake env lean Audit.lean
```

Cross-checks (need a clone of swmm5-raspipe beside this folder, and gcc):

```
cd crosscheck/c_vs_lean && ./extract.sh ../../../swmm5-raspipe/src/solver/raspipe.c
gcc -O0 -ffp-contract=off -o harness harness.c -lm && python3 run_compare.py 1000 && ./mutate.sh
python3 crosscheck/booking/booking_check.py ../swmm5-raspipe
python3 crosscheck/node_tail/tail_check.py ../swmm5-raspipe   # code before or after the F2 fix; it says which
python3 crosscheck/figure.py
```

### Checked on every push

GitHub Actions (`.github/workflows/lean.yml`) rebuilds every stage on the pinned toolchain. It fails the build if any source file contains `sorry` or `admit`, or if any audited theorem depends on an axiom beyond Lean's standard three (`scripts/check_axioms.py`). A second, informational job tries the latest stable Lean, v4.37.0.

## What is proved

| Stage | File | Code (`raspipe.c` lines) | Result |
|---|---|---|---|
| 1 | `S1_TabSplit.lean` | `tabSplit`, `cellV` (321-372) | The repair loop makes the volumes nondecreasing; `t1 - t2` is the slope; `t1`, `t2` never fall and `t2 ≤ t1`; `v1 - v2` reproduces the table at every point; `cellV` is the linear interpolation, continuous at every point. **The code's arrays are exactly the ramp sums** of hecras1d-lean, `V(x) = v_0 + Σ dlt_j max(x - e_j, 0)`. |
| 2 | `S2_TabFind.lean` | `tabFind`, `cellV` (347-372), nested reads (771-799) | **`tabFind` returns -1 exactly below the table and otherwise the one interval that holds the level, for any hint.** The volume never falls; `V = V1 - V2`; `V1` and `V2` are convex with slopes `t1`, `t2`, so the frozen tangent of the nested Newton never overstates `V2`. |
| 3 | `S3_FaceLaw.lean` | `faceConduit` (880-1011), `faceFlow` (601-618) | Full equations: `u = 2B/(I + s)` solves `u (I + dt cf |u|) = B` exactly, keeps the sign of `B`, is at most `|B|/I`, and `dudB = 1/s` is its exact derivative. Diffusion wave: `dt cf u|u| = B` exactly, the linear piece meets it at `B0`, and the law never decreases. The clipped face flow never decreases with the level behind it or increases with the level in front. The wetted-area cap never turns a flow around before the cell drains. |
| 4 | `S4_Fluxes.lean` | `fluxes` (620-654) | **The assembled matrix is a Z-matrix and every column of unknowns sums to at least its plan area**, the "unsymmetric M-matrix" of the file header. Face terms cancel over all cells. |
| 5 | `S5_Pivots.lean` | `ldlNumeric` (537-586) | Gaussian elimination in any order keeps both properties, so **every pivot is at least the column bound**: never negative for plain Newton, at least `SEALAREA = 1e-6 ft²` for nested Newton. |
| 6 | `S6_Comparison.lean` | `residual` (665-678), `nestedNewton` (737-838) | **Comparison principle** for the code's face law, unsymmetric and clipped: `F(y) ≤ F(r)` at the unknowns and `y ≤ r` at the stages give `V(y) ≤ V(r)` in every cell. So **cell volumes are unique**, levels are unique wherever a table strictly increases, and **an outer nested-Newton iterate never holds more water than the solution, from any start**. |
| 7 | `S7_Ledger.lean` | `advance` ledger (2112-2139), SWMM's booking | **The solver's ledger is exact**: the printed `start + in - out - flood - end` is minus the sum of the final residuals; the flood and floor clamps move no water. SWMM's continuity report differs from it by a booking term (Finding F1). |
| 8 | `S8_SubSteps.lean` | `advanceAll` (2205-2243) | A pipe step is positive and never passes the routing step; where the floor does not bind, `r · dtS` stays at or below the Courant target; **the loop ends** within `N + 2` pipe steps when the routing step is at most `N · min(dtMin, 15 s)`, whatever the Courant rates. |
| 9 | `S9_Backtrack.lean` | `backtrack` (1844-1913) | The walk is finite, and **the advected velocity stays within the range of the old velocities it passes**, the junction velocity and 0. |
| 10 | `S10_Findings.lean` | `buildNodeTable` (1362-1371) | Finding F2. |

## Findings

| # | Finding | Kind | Evidence | Status |
|---|---|---|---|---|
| F1 | SWMM's flow routing continuity error for a RASPIPE run is not the solver's error: it is a booking term, `dt_N/2 (Q_N + F_N) - dt_1/2 q_0` plus a drift when the routing step changes | Proved identity; measured on 39 runs | `swmm_report_gap`; `crosscheck/booking`: all 39 RASPIPE decks match to 9.8e-7 ft³ | Not changed; RP-22 in the RASPIPE register |
| F2 | A manhole cell that can pond stops counting `RASPIPE_PRESSURE_AREA` storage above its last table point | Proved from the code; shown on EXTRAN 1 | `tail_storage_gap`; `crosscheck/node_tail`: 8 manholes, slope 1000 ft² above the rim where 1012.566 ft² was meant | Fixed ([#3](https://github.com/SWMMBobSWMM6/swmm5-raspipe/pull/3), merged), RP-20 |
| F3 | "Largest volume residual" in the RASPIPE report includes solves that were thrown away | Code reading; shown on a test deck | `tests/v/f2.inp` reports 3,794 ft³ with no step left unsolved and a ledger of 1.3e-6 ft³ | Fixed ([#4](https://github.com/SWMMBobSWMM6/swmm5-raspipe/pull/4), merged), RP-21 |

F1 and F3 are about what the report says, and change no computed level or flow. F2 is an inconsistency in storage that appears only with `ALLOW_PONDING YES`, a ponded area and `RASPIPE_PRESSURE_AREA > 0`; on EXTRAN 1 with 1000 ft² (92.9 m²) of ponding its fix moves the peak head at node 80408 by 0.013 ft (4 mm), and the head at any one moment by at most 0.31 ft (0.096 m).

The proofs model build `239a0d3a930f`, the code before the fixes, and the line numbers below are that build's. Bob merged the fixes for F2 and F3 into swmm5-raspipe on December 15, 2026. The release that carries them, app 1.4.1 with engine 1.3.1, is [#5](https://github.com/SWMMBobSWMM6/swmm5-raspipe/pull/5).

**F1: SWMM's continuity report books RASPIPE's flows differently.** SWMM's `routing_execute` books each step's flows for half the new step at its start and half at its end:

```c
    // --- update mass balance totals over previous half time step
    massbal_updateRoutingTotals(routingStep/2.);          // routing.c line 220
    ...
    // --- update mass balance totals over the current half time step
    massbal_updateRoutingTotals(routingStep / 2.);        // routing.c line 264
```

That is right for a flow that is a value at an instant. RASPIPE integrates lateral inflow by the trapezoid and hands SWMM outflow and flooding as means over the step:

```c
        Cell[i].src = 0.5 * (Node[i].oldLatFlow + Node[i].newLatFlow) - Node[i].losses;   // line 1941
        f->Qbar = (NSub == 1) ? f->Q : f->Qsum / dt;                                      // line 2303
        if (!Cell[i].canPond && FloodV[i] > 0.0) Node[i].overflow = FloodV[i] / dt;        // line 2323
```

`swmm_report_gap` proves SWMM's residual (booked inflow plus initial storage, minus booked outflow, flooding and final storage) equals the solver's ledger residual plus `dt_N/2 (Q_N + F_N) - dt_1/2 q_0 + Σ_k (Q_k + F_k)(dt_k - dt_{k+1})/2`. With a fixed step the last term is zero (`drift_fixed`). Every deck here starts with no lateral inflow, so the `q_0` term is proved but not exercised; the drift term is exercised by `d60` and `dd`, whose routing step varies. `crosscheck/booking/booking_check.py` adds two prints to the engine (SWMM's booked totals; each step's length, outflow and flood rate) and runs every RASPIPE deck in `tests/v` and `hecras/decks`: the identity holds in all 39 runs to within 9.8e-7 ft³. On `tests/v/w1.inp` (a steady 5 cfs through two pipes, 5 s steps) the run ends with 5 cfs (0.142 m³/s) leaving the outfall, so SWMM books 12.5 ft³ (0.354 m³) that never moved and prints a continuity error of 0.033 %; the solver's own ledger closes to 6.0e-5 ft³. On HEC's EXTRAN decks the same term is a few ft³ against far larger inflow volumes, so their reports round to 0.000 %. Ways to remove it: hand SWMM the end-of-step flows it expects, or book SWMM's totals from the solver's ledger. The fixes do not change it; the RASPIPE defect register carries it as RP-22.

**F2: a ponding manhole loses its pressure storage above its last table point.** `buildNodeTable` adds the storage at each table point and then gives `tabSplit` the ponded area alone as the slope above the last point:

```c
        if (RasPipePressArea > 0.0 && e[m] > crown)
            v += RasPipePressArea * bar * (e[m] - crown);                                   // lines 1366-1367
    ...
    tabSplit(t, c->canPond ? Node[i].pondedArea : TFLOOD);                                 // line 1371
```

A pipe cell's tail does include it (`tabSplit(t, RasPipePressArea * p->barrels)`, line 1395). `tail_storage_gap` proves the missing volume above the last point is exactly `P · bar · (η - e[n-1])`, and `tail_no_gap_below` that nothing changes below it. `crosscheck/node_tail/tail_check.py` runs HEC's EXTRAN 1 deck with `RASPIPE_PRESSURE_AREA 12.566`, `ALLOW_PONDING YES` and 1000 ft² (92.9 m²) of ponded area at every junction: all 8 manholes that borrow pipe pieces have a plan area of 25.132 ft² just below the rim and 1000 ft² above it, where 1012.566 ft² was meant. For a manhole that cannot pond the tail is `TFLOOD = 1e7 ft²` and the missing 12.566 ft² is a relative 1e-6. **Fixed** ([#3](https://github.com/SWMMBobSWMM6/swmm5-raspipe/pull/3)). The tail now has the slope the table was built with:

```c
    tail = c->canPond ? Node[i].pondedArea : TFLOOD;
    if (RasPipePressArea > 0.0) tail += RasPipePressArea * bar;
    tabSplit(t, tail);
```

Run on the fixed code, the same check gives 1012.566 ft² (94.07 m²) above the rim at all 8 manholes (`crosscheck/node_tail/tail_output_fixed.txt`). On the 63 decks in the swmm5-raspipe repository, none of which ponds, 58 `.out` files are unchanged byte for byte and the other 5 differ only in flooding rate, by less than 1e-6 cfs.

**F3: the "Largest volume residual" counts thrown-away solves.** `nestedNewton` records its residual whether or not the solve converged. An unconverged solve is retried, after `trimDemand` or in the next trial of the same step, and the step counts as unsolved only if its last solve fails (lines 2057-2066, 2110):

```c
    if (!done) StatFail++;
    MaxRes = MAX(MaxRes, rmax);                            // line 836
```

On `tests/v/f2.inp` (a stress deck with the Courant control off) the report reads "Largest volume residual . 3.794e+03 ft3" (107 m³), with 315 unconverged nested solves, no step left unsolved, and a ledger of 1.3e-6 ft³. The volume the run kept was never that far out.

**Fixed** ([#4](https://github.com/SWMMBobSWMM6/swmm5-raspipe/pull/4)). Each solve records its residual in `LastRes`, and `advance` folds into `MaxRes` only the residual of the solve whose levels the step keeps; the worst unconverged solve gets its own report line. On `f2.inp` the report now reads "Largest volume residual . 3.400e-07 ft3" and "Worst unconverged solve . 3.794e+03 ft3". No `.out` file changed on any of the 63 decks.

**A comment to correct.** `plainNewton` says "The solution of the system is unique, so any iterate that closes the volume balance is the answer" (line 682). `volumes_unique` proves the cell volumes are unique for the code's face law, so accepting any closing iterate is right. The levels are unique only where tables strictly increase; in a full pipe cell with a flat table they are not, which the `SEALAREA` comment at lines 804-806 says. The comment is unchanged.

## Cross-check: the Lean models against the compiled C

`crosscheck/c_vs_lean/extract.sh` copies `tabAlloc`, `tabSplit`, `tabFind`, `cellV`, the whole sparse L D U (`mdOrder`, `ldlSymbolic`, `ldlNumeric`, `ldlSolve`) and the step choice of `advanceAll` out of `raspipe.c` by line number, unchanged (source SHA-256 `84a582dfa7381190…`). `harness.c` runs them; `Compare.lean` runs the Lean models on the same inputs in exact rationals; `run_compare.py` generates the cases (binary fractions, so C reads them exactly) and compares with a relative tolerance of 1e-9.

| Compared | Cases | Disagreements |
|---|---|---|
| `t1`, `t2`, `v1`, `v2` after `tabSplit` (1000 tables, some with falling volumes) | 22,372 values | 0 |
| `tabFind` index and `cellV` (random hints, points on and between break points, below and above the table) | 14,000 lookups | 0 |
| pipe step chosen by `advanceAll` | 1,000 | 0 |
| pivots of `ldlNumeric` in its minimum-degree order, against Gaussian elimination in that order (500 random matrices of the code's form) | 2,271 | 0 |

`mutate.sh` is the control: four deliberate one-line changes to the extracted C (in the split, the binary search, the halving rule and the pivot update) are each caught (`mutation_output.txt`). The binary-search change moves 427 interval indices but no volume, because the volume is continuous at break points, as `cellVAt_end` says.

![figure](docs/figure.png)

Left: Finding F1 on all 39 RASPIPE decks. Right: the 2,271 pivots that RASPIPE's own `ldlNumeric` computes, never below the smallest column sum of their matrix (Stage 5).

## What this does not show

- These are proofs about Lean models of the C functions, written by reading the code. The differential test ties four of them (`tabSplit`, `tabFind`/`cellV`, the step choice, `ldlNumeric`) to the compiled C on 39,643 values. The others (`faceConduit`, `fluxes`, the ledger, `backtrack`) are modelled by hand and are not run against the C.
- Rationals, not IEEE doubles. Rounding, the tiny-pivot cut of line 584, the `1e-6` loop test of `advanceAll` and the floating `fabs`/`sqrt` are not modelled. Square roots enter as numbers with their defining property.
- Not proved: that the nested Newton converges or ends (Stage 6 proves only that an outer iterate never overshoots), that a solution exists, the trial loop's convergence test, `faceOpen`, `faceSecant`, `limitPumps`, `trimDemand`, the critical-flow cap, culverts, pumps and regulators (`faceOther`), `projectStages`, the warm up, quality routing, and the table building itself (`buildPipeTable`, `pieceV`, the geometry tables). Their outputs enter the theorems only through hypotheses (`a, b ≥ 0`, sorted break points, nonnegative tail, first volume 0).
- F1 is measured on the decks in the swmm5-raspipe repository; F2 on one deck with ponding added. No field data.
- The theorems describe build `239a0d3a930f`. The fixes are checked by running the engine (above), not by new theorems.
- `raspipe.c` was written by the same AI that wrote these proofs. The proofs are checked by the Lean kernel and the cross-checks by running the C, but the choice of what to model, and the reading of the code behind each model, have not been checked by a person.

## Layout

```
RasPipeLean/Basic.lean               Rat helpers and finite sums (from epanet23-lean)
RasPipeLean/Ramp.lean                ramps and their sums (from hecras1d-lean)
RasPipeLean/S1_TabSplit .. S10_Findings   the ten stages above
Audit.lean                           axiom audit
crosscheck/c_vs_lean/                extracted C, harness, Lean runner, comparison, mutation control
crosscheck/booking/                  Finding F1 on every RASPIPE deck
crosscheck/node_tail/                Finding F2 on EXTRAN 1 with ponding, before and after the fix
crosscheck/figure.py                 docs/figure.png
docs/build_findings.js               builds docs/RASPIPE-Lean-Findings.docx from the cross-check outputs
```

## AI use

Built with Claude, Anthropic's AI model, in December 2026, under the direction of Robert (Bob) Dickinson, who asked for a Lean proof of the SWMM5 RASPIPE code after the one of HEC's published method. Responsibility for the work is his. Claude chose the functions and theorems, wrote all the Lean, the C harness, the Python cross-checks and this text, and found the three findings. The proofs are checked by the Lean kernel; the cross-check numbers come from running the code. `raspipe.c` itself was also written by Claude (November 2026), so code and proofs share an author; the mechanical checks are what keeps that from being self-grading. Claude also wrote the fixes for F2 and F3 and the tests behind them; Bob merged them into swmm5-raspipe on December 15, 2026 (#3 and #4; the 1.4.1 release is #5). F1 and the `plainNewton` comment are unchanged.

## License

MIT. See `LICENSE`.
