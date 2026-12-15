// Builds docs/RASPIPE-Lean-Findings.docx. Numbers come from the cross-check outputs:
// crosscheck/c_vs_lean/compare_result.json, crosscheck/booking/booking_output.txt,
// crosscheck/node_tail/tail_output.txt.
// Usage: node docs/build_findings.js   (from the repository root)
const fs = require('fs');
const path = require('path');
const {
  Document, Packer, Paragraph, TextRun, Table, TableRow, TableCell, ImageRun,
  WidthType, ShadingType, AlignmentType, HeadingLevel, LevelFormat, BorderStyle,
} = require('docx');

const ROOT = path.join(__dirname, '..');
const CX = JSON.parse(fs.readFileSync(path.join(ROOT, 'crosscheck', 'c_vs_lean', 'compare_result.json'), 'utf8'));
const f0 = (x) => Math.round(x).toLocaleString('en-US');
const FT3 = 0.0283168466, FT2 = 0.09290304, CFS = 0.0283168466;

// --- booking check: one row per RASPIPE run
const book = {};
for (const line of fs.readFileSync(path.join(ROOT, 'crosscheck', 'booking', 'booking_output.txt'), 'utf8').split('\n').slice(1)) {
  const c = line.trim().split(/\s+/);
  if (c.length < 10 || isNaN(Number(c[1]))) continue;
  book[c[0]] = { dt: +c[1], q0: +c[2], QN: +c[3], FN: +c[4], drift: +c[5], swmm: +c[6], pred: +c[7], diff: +c[8], pct: +c[9] };
}
const runs = Object.keys(book);
const maxDiff = Math.max(...runs.map((k) => Math.abs(book[k].diff)));

// --- node tail check
const tail = fs.readFileSync(path.join(ROOT, 'crosscheck', 'node_tail', 'tail_output.txt'), 'utf8')
  .split('\n').map((l) => l.trim().split(/\s+/)).filter((c) => c.length >= 8 && c[0] !== 'node' && c[0] !== 'code:');

const CXTOTAL = CX.table_values + CX.queries + CX.steps + CX.pivots;

const FONT = 'Arial';
const p = (text, opts = {}) => new Paragraph({
  spacing: { after: 120, line: 276 }, ...opts,
  children: (Array.isArray(text) ? text : [text]).map((t) => (typeof t === 'string' ? new TextRun(t) : t)),
});
const b = (t) => new TextRun({ text: t, bold: true });
const i = (t) => new TextRun({ text: t, italics: true });
const code = (t) => new TextRun({ text: t, font: 'Consolas', size: 18 });
const h1 = (t) => new Paragraph({ heading: HeadingLevel.HEADING_1, children: [new TextRun(t)] });
const h2 = (t) => new Paragraph({ heading: HeadingLevel.HEADING_2, children: [new TextRun(t)] });
const codeBlock = (lines) => lines.map((l, k) => new Paragraph({
  spacing: { after: k === lines.length - 1 ? 160 : 0, line: 240 },
  shading: { type: ShadingType.CLEAR, fill: 'F1F5F9', color: 'auto' },
  indent: { left: 240 },
  children: [code(l)],
}));
const bullet = (parts) => new Paragraph({
  numbering: { reference: 'bullets', level: 0 }, spacing: { after: 80, line: 264 },
  children: (Array.isArray(parts) ? parts : [parts]).map((t) => (typeof t === 'string' ? new TextRun(t) : t)),
});

const border = { style: BorderStyle.SINGLE, size: 4, color: 'CBD5E1' };
const borders = { top: border, bottom: border, left: border, right: border };
function table(widths, rows, header = true) {
  const total = widths.reduce((a, c) => a + c, 0);
  return new Table({
    width: { size: total, type: WidthType.DXA },
    columnWidths: widths,
    rows: rows.map((r, ri) => new TableRow({
      tableHeader: header && ri === 0,
      cantSplit: true,
      children: r.map((cell, ci) => new TableCell({
        borders,
        width: { size: widths[ci], type: WidthType.DXA },
        shading: header && ri === 0 ? { type: ShadingType.CLEAR, fill: 'E2E8F0', color: 'auto' } : undefined,
        margins: { top: 60, bottom: 60, left: 100, right: 100 },
        children: [new Paragraph({
          spacing: { after: 0, line: 252 },
          children: [new TextRun({ text: String(cell), bold: header && ri === 0, size: 19 })],
        })],
      })),
    })),
  });
}
const gap = () => new Paragraph({ spacing: { after: 60 }, children: [] });

// ---------------------------------------------------------------- summary
const summary = [
  p('This is a Lean 4 proof about the code of SWMM5 RASPIPE: the functions in src/solver/raspipe.c of engine 1.3, build 239a0d3a930f, Bob\'s EPA SWMM 5.2.4 fork that routes pipes with a port of the HEC-RAS pipe network method. The companion project, hecras1d-lean, proves the method as HEC publishes it. This one models the C functions themselves, loop by loop, and runs four of the models against the compiled C. It has ten stages, 174 theorems and lemmas in about 2,700 lines of core Lean 4 with no Mathlib. A clean build takes about 8 seconds and gives no warnings. There is no sorry, and the 60 main theorems use no axioms beyond Lean\'s standard three. GitHub Actions repeats the build and both checks on every push.'),
  p('Most of the news is good. The arrays tabSplit builds are exactly the ramp sums the method needs, and tabFind returns the interval that holds the level for any hint. The face flow law is exact and never runs uphill. The matrix fluxes assembles is the "unsymmetric M-matrix" the file header promises, so every pivot ldlNumeric computes is at least zero for plain Newton and at least SEALAREA (1e-6 ft²) for nested Newton, in any elimination order. A comparison principle for the code\'s own clipped, unsymmetric face law gives unique cell volumes and an outer nested-Newton iterate that never holds more water than the answer, from any start. The solver\'s ledger is exact, the pipe-step loop always ends, and the backtrack stays within the velocities it passes. The four models that run against the C agree on all ' + f0(CXTOTAL) + ' values compared.'),
  p('There are three findings. F1 and F3 change no computed level or flow, and F2 does only with ponding on. F1: SWMM\'s flow routing continuity error for a RASPIPE run is a booking term, not a solver error, because SWMM books flows at the ends of a step and RASPIPE hands it means over the step. F2: a manhole that can pond stops counting RASPIPE_PRESSURE_AREA storage above its last table point. F3: the report\'s "Largest volume residual" includes solves that were thrown away. One code comment also claims more uniqueness than holds. Bob merged fixes for F2 and F3 into swmm5-raspipe on December 15, 2026 (pull requests #3 and #4), and the release that carries them, engine 1.3.1, is pull request #5; F1 stays in its defect register as RP-22. The proofs model the code before the fixes, build 239a0d3a930f.'),
];

const findingsTable = table([520, 3300, 1500, 2540, 1500], [
  ['#', 'Finding', 'Kind', 'Evidence', 'Status'],
  ['F1', 'SWMM\'s continuity error for a RASPIPE run equals the solver\'s ledger plus dt_N/2 (Q_N + F_N) − dt_1/2 q_0 plus a drift when the routing step changes', 'Proved identity, measured on every RASPIPE deck', `swmm_report_gap; crosscheck/booking: ${runs.length} runs match to ${maxDiff.toExponential(1)} ft³`, 'Not changed; RP-22 in the RASPIPE register'],
  ['F2', 'A ponding manhole drops RASPIPE_PRESSURE_AREA storage above its last table point', 'Proved from the code, shown on EXTRAN 1', `tail_storage_gap; crosscheck/node_tail: ${tail.length} manholes, 1000 ft² above the rim where 1012.566 ft² was meant`, 'Fixed (pull request #3, merged), RP-20'],
  ['F3', '"Largest volume residual" includes discarded unconverged solves', 'Code reading, shown on a test deck', 'tests/v/f2.inp reports 3,794 ft³ with no step left unsolved and a ledger of 1.3e-6 ft³', 'Fixed (pull request #4, merged), RP-21'],
]);

// ---------------------------------------------------------------- stages
const stageTable = table([840, 2100, 6420], [
  ['Stage', 'Code (raspipe.c lines)', 'Proved'],
  ['1', 'tabSplit, cellV (321-372)', 'The repair loop makes the volumes nondecreasing; t1 − t2 is the slope; t1 and t2 never fall and t2 ≤ t1; v1 − v2 is the table at every point; cellV is the linear interpolation and continuous at every point. The arrays are exactly the ramp sums V(x) = v_0 + Σ dlt_j max(x − e_j, 0).'],
  ['2', 'tabFind, cellV (347-372), nested reads (771-799)', 'tabFind returns −1 exactly below the table and otherwise the one interval that holds the level, for any hint. The volume never falls; V = V1 − V2; V1 and V2 are convex with slopes t1 and t2, so the frozen tangent of nested Newton never overstates V2.'],
  ['3', 'faceConduit (880-1011), faceFlow (601-618)', 'u = 2B/(I + s) solves u (I + dt cf |u|) = B exactly, keeps the sign of B, is at most |B|/I, and dudB = 1/s is its exact derivative. Diffusion wave: dt cf u|u| = B exactly, the linear piece meets it at B0, and the law never decreases. The clipped face flow never decreases with the level behind it nor increases with the level in front. The wetted-area cap never turns a flow around.'],
  ['4', 'fluxes (620-654)', 'The assembled matrix is a Z-matrix and every column of unknowns sums to at least its plan area. Face terms cancel over all cells.'],
  ['5', 'ldlNumeric (537-586)', 'Gaussian elimination in any order keeps both properties, so every pivot is at least the column bound: never negative for plain Newton, at least SEALAREA for nested Newton.'],
  ['6', 'residual (665-678), nestedNewton (737-838)', 'Comparison principle for the code\'s face law: F(y) ≤ F(r) at the unknowns and y ≤ r at the stages give V(y) ≤ V(r) in every cell. Cell volumes are unique; levels are unique wherever a table strictly increases; an outer nested-Newton iterate never holds more water than the solution, from any start.'],
  ['7', 'advance ledger (2112-2139)', 'The printed start + in − out − flood − end is minus the sum of the final residuals; the flood and floor clamps move no water. SWMM\'s report differs from it by a booking term (F1).'],
  ['8', 'advanceAll (2205-2243)', 'A pipe step is positive and never passes the routing step; where the floor does not bind, r · dtS stays at or below the Courant target; the loop ends within N + 2 pipe steps when the routing step is at most N · min(dtMin, 15 s), whatever the Courant rates.'],
  ['9', 'backtrack (1844-1913)', 'The walk is finite and the advected velocity stays within the range of the old velocities it passes, the junction velocity and 0.'],
  ['10', 'buildNodeTable (1362-1371)', 'Finding F2: the missing volume above the last point is exactly P · bar · (η − e[n−1]); nothing changes below it.'],
]);

const img = fs.readFileSync(path.join(ROOT, 'docs', 'figure.png'));
const figure = new Paragraph({
  alignment: AlignmentType.CENTER, spacing: { before: 160, after: 60 }, keepNext: true,
  children: [new ImageRun({ type: 'png', data: img, transformation: { width: 624, height: 261 } })],
});
const caption = p([i(`Left: F1 on all ${runs.length} RASPIPE decks. SWMM's booked inflow minus outflow, flooding and storage change equals the Lean identity (solver ledger plus the booking term) to within ${maxDiff.toExponential(1)} ft³ in every run. Right: the ${f0(CX.pivots)} pivots RASPIPE's own ldlNumeric computed on ${CX.matrices} random matrices of the code's form. None falls below the smallest column sum of its matrix (Stage 5).`)]);

// ---------------------------------------------------------------- findings
const w1 = book.w1, f1 = book.f1;
const F1 = [
  h2('Finding F1: SWMM\'s continuity report books RASPIPE\'s flows differently'),
  p('SWMM\'s routing_execute books each step\'s flows for half the new step at its start and half at its end:'),
  ...codeBlock([
    '    // --- update mass balance totals over previous half time step',
    '    massbal_updateRoutingTotals(routingStep/2.);          // routing.c line 220',
    '    ...',
    '    // --- update mass balance totals over the current half time step',
    '    massbal_updateRoutingTotals(routingStep / 2.);        // routing.c line 264',
  ]),
  p('That is right for a flow that is a value at an instant. RASPIPE integrates lateral inflow by the trapezoid rule and hands SWMM its outflow and flooding as means over the step:'),
  ...codeBlock([
    'Cell[i].src = 0.5 * (Node[i].oldLatFlow + Node[i].newLatFlow) - Node[i].losses;   // 1941',
    'f->Qbar = (NSub == 1) ? f->Q : f->Qsum / dt;                                      // 2303',
    'if (!Cell[i].canPond && FloodV[i] > 0.0) Node[i].overflow = FloodV[i] / dt;        // 2323',
  ]),
  p('swmm_report_gap proves that SWMM\'s residual (booked inflow plus initial storage, minus booked outflow, flooding and final storage) is the solver\'s own residual plus a booking term:'),
  ...codeBlock([
    'theorem swmm_report_gap (q Q F dt : Nat → Rat) (S0 SN : Rat) (N : Nat) (hN : 0 < N) :',
    '    (swmmBook q dt N + S0 - swmmBook Q dt N - swmmBook F dt N - SN) =',
    '    (trapezoid q dt N + S0 - rectangle Q dt N - rectangle F dt N - SN) +',
    '      ((Q N + F N) * (dt N / 2) - q 0 * (dt 1 / 2) + drift Q dt N + drift F dt N)',
  ]),
  p('The drift is Σ (Q_k + F_k)(dt_k − dt_{k+1})/2 and is zero with a fixed step (drift_fixed). crosscheck/booking/booking_check.py adds two prints to the engine, SWMM\'s booked totals and each step\'s length, outflow and flood rate, and runs every RASPIPE deck in tests/v and hecras/decks. The identity holds in all ' + runs.length + ' runs to within ' + maxDiff.toExponential(1) + ' ft³. Two decks with no routing steps (hs1, hs2) are skipped.'),
  table([1500, 900, 1300, 1300, 2160, 2200], [
    ['Deck', 'dt_N, s', 'Q_N, cfs', 'Drift, ft³', 'SWMM residual, ft³', 'SWMM continuity'],
    ['w1', String(w1.dt), `${w1.QN.toFixed(3)} (${(w1.QN * CFS).toFixed(3)} m³/s)`, w1.drift.toFixed(3), `${w1.swmm.toFixed(2)} (${(w1.swmm * FT3).toFixed(3)} m³)`, `${w1.pct.toFixed(3)} %`],
    ['f1', String(f1.dt), `${f1.QN.toFixed(2)} (${(f1.QN * CFS).toFixed(2)} m³/s)`, f1.drift.toFixed(3), `${f1.swmm.toFixed(1)} (${(f1.swmm * FT3).toFixed(1)} m³)`, `${f1.pct.toFixed(3)} %`],
    ['unif', String(book.unif.dt), `${book.unif.QN.toFixed(3)}`, book.unif.drift.toFixed(3), book.unif.swmm.toFixed(2), `${book.unif.pct.toFixed(3)} %`],
    ['d60', String(book.d60.dt), `${book.d60.QN.toFixed(3)}`, book.d60.drift.toFixed(4), book.d60.swmm.toFixed(4), `${book.d60.pct.toFixed(3)} %`],
    ['p06_pa (EXTRAN 1)', String(book.p06_pa.dt), `${book.p06_pa.QN.toFixed(3)}`, book.p06_pa.drift.toFixed(3), book.p06_pa.swmm.toFixed(3), `${book.p06_pa.pct.toFixed(3)} %`],
  ]),
  gap(),
  p(`On w1, a steady 5 cfs through two pipes with 5 s steps, the run ends with 5 cfs leaving the outfall, so SWMM books 12.5 ft³ (0.354 m³) that never moved and prints a continuity error of 0.033 %, while the solver's own ledger closes to 6.0e-5 ft³. On HEC's EXTRAN decks the same term is a few ft³ against far larger inflow volumes, and the reports round to 0.000 %. Every deck here starts with no lateral inflow, so the q_0 term is proved but not exercised; the drift is exercised by d60 and dd, whose routing step varies.`),
  p([b('What it means. '), 'The small positive continuity errors that RASPIPE runs print (0.006 % to 0.035 % on the test decks) are not lost water. Two ways to remove them: hand SWMM end-of-step flows, which is what its half-step booking expects, or book SWMM\'s routing totals from the solver\'s ledger. The fixes do not change it; the RASPIPE defect register carries it as RP-22.']),
];

const F2 = [
  h2('Finding F2: a ponding manhole loses its pressure storage above the last table point'),
  p('buildNodeTable adds RASPIPE_PRESSURE_AREA storage at each table point, then gives tabSplit the ponded area alone as the plan area above the last point:'),
  ...codeBlock([
    '        if (RasPipePressArea > 0.0 && e[m] > crown)',
    '            v += RasPipePressArea * bar * (e[m] - crown);                // lines 1366-1367',
    '    ...',
    '    tabSplit(t, c->canPond ? Node[i].pondedArea : TFLOOD);              // line 1371',
  ]),
  p('A pipe cell\'s tail does include it:'),
  ...codeBlock(['    tabSplit(t, RasPipePressArea * p->barrels);                         // line 1395']),
  p('tail_storage_gap proves the volume lost above the last point is exactly the dropped area times the height above it, and tail_no_gap_below that nothing changes below it:'),
  ...codeBlock([
    'theorem tail_storage_gap (t : RawTab) (h : t.Good) (A δ : Rat) (hA : 0 ≤ A) (hδ : 0 ≤ δ)',
    '    {x : Rat} (hx : t.e (t.n - 1) ≤ x) (hint : Nat) :',
    '    (t.withTail (A + δ)).cellV x hint - (t.withTail A).cellV x hint',
    '      = δ * (x - t.e (t.n - 1))',
  ]),
  p(`crosscheck/node_tail/tail_check.py prints each manhole table as built and runs HEC's EXTRAN 1 deck with RASPIPE_PRESSURE_AREA 12.566 (1.167 m²), ALLOW_PONDING YES and 1000 ft² (92.9 m²) of ponded area at every junction. All ${tail.length} manholes that borrow pipe pieces have a plan area of 25.132 ft² (2.335 m²) just below the rim, 12.566 for the shaft and 12.566 for the pressure storage, and 1000.000 ft² above it, where 1012.566 ft² (94.07 m²) was meant.`),
  table([1500, 1500, 1900, 2000, 2460], [
    ['Node', 'Crown, ft', 'Last point, ft', 'Area below, ft²', 'Area above, ft² (meant)'],
    ...tail.map((c) => [c[0], c[3], c[4], c[5], `${c[6]} (${c[7]})`]),
  ]),
  gap(),
  p([b('What it means. '), 'The missing area is 1.2 % of the intended 1012.566 ft² here, and it matters only with ponding, a ponded area and RASPIPE_PRESSURE_AREA > 0 together. For a manhole that cannot pond the tail is TFLOOD = 1e7 ft² and the missing 12.566 ft² is a relative 1e-6. On EXTRAN 1 with 1000 ft² of ponding, fixing it moves the peak head at node 80408 by 0.013 ft (4 mm), and the head at any one moment by at most 0.31 ft (0.096 m).']),
  p([b('Fixed. '), 'Pull request #3 to swmm5-raspipe, merged December 15, 2026, gives the tail the slope the table was built with:']),
  ...codeBlock([
    '    tail = c->canPond ? Node[i].pondedArea : TFLOOD;',
    '    if (RasPipePressArea > 0.0) tail += RasPipePressArea * bar;',
    '    tabSplit(t, tail);',
  ]),
  p('Run on the fixed code, the tail check gives 1012.566 ft² (94.07 m²) above the rim at all 8 manholes (crosscheck/node_tail/tail_output_fixed.txt). On the 63 decks in the swmm5-raspipe repository, none of which ponds, 58 .out files are unchanged byte for byte and the other 5 differ only in flooding rate, by less than 1e-6 cfs.'),
];

const F3 = [
  h2('Finding F3: "Largest volume residual" counts thrown-away solves'),
  p('nestedNewton records its residual whether or not the solve converged. An unconverged solve is retried, after trimDemand or in the next trial of the same step, and the step counts as unsolved only if its last solve fails (lines 2057-2066 and 2110):'),
  ...codeBlock([
    '    if (!done) StatFail++;',
    '    MaxRes = MAX(MaxRes, rmax);                            // line 836',
  ]),
  p('On tests/v/f2.inp, a stress deck with the Courant control off, the report reads:'),
  ...codeBlock([
    '  Fallback solves ......... 4044',
    '  Volume ledger (ft3) ..... start 0.000 + in 3884922.600 - out 3563849.193',
    '                            - flood 312908.857 - end 8164.550 = 1.300e-06',
    '  Largest volume residual . 3.794e+03 ft3',
    '  Unconverged nested solves 315',
    '  Steps left unsolved ..... 0',
  ]),
  p('The volume the run kept was never 3,794 ft³ (107 m³) out: no step was left unsolved and the ledger closes to 1.3e-6 ft³.'),
  p([b('Fixed. '), 'Pull request #4 to swmm5-raspipe, merged December 15, 2026: each solve records its residual, only the residual of the solve whose levels the step keeps goes into the largest, and the worst unconverged solve gets its own report line. On f2.inp the report now reads 3.400e-07 ft³ for the largest volume residual and 3.794e+03 ft³ for the worst unconverged solve. No .out file changed on any of the 63 decks.']),
  h2('A comment to correct'),
  p('plainNewton says "The solution of the system is unique, so any iterate that closes the volume balance is the answer" (line 682). volumes_unique proves the cell volumes are unique for the code\'s face law, so accepting any closing iterate is right. The levels are unique only where tables strictly increase. In a full pipe cell with a flat table they are not, which is what the SEALAREA comment at lines 804-806 says. The comment should say volumes. It is unchanged.'),
];

// ---------------------------------------------------------------- cross-check
const cxTable = table([4300, 2400, 2660], [
  ['Compared, C against Lean', 'Values', 'Disagreements'],
  ['t1, t2, v1, v2 after tabSplit (1,000 tables, some with falling volumes)', f0(CX.table_values), String(CX.table_bad)],
  ['tabFind index and cellV (random hints, points on and between break points, below and above)', f0(CX.queries), String(CX.find_bad + CX.cellv_bad)],
  ['pipe step chosen by advanceAll', f0(CX.steps), String(CX.step_bad)],
  [`pivots of ldlNumeric in its own minimum-degree order (${CX.matrices} matrices)`, f0(CX.pivots), String(CX.pivot_bad)],
]);
const mutTable = table([5000, 4360], [
  ['Deliberate change to the extracted C', 'Caught'],
  ['tabSplit: d >= 0 and half of each fall', '2,102 table values, 1,977 volumes'],
  ['tabFind: x > e[m] in place of x >= e[m]', '427 interval indices, 0 volumes'],
  ['advanceAll: 0.6 × rem in place of 0.5 × rem', '4 step choices'],
  ['ldlNumeric: Ux in place of Lx in the pivot update', '386 pivots'],
]);

const limits = [
  `These are proofs about Lean models of the C functions, written by reading the code. The differential test ties four of them (tabSplit, tabFind and cellV, the step choice, ldlNumeric) to the compiled C on ${f0(CXTOTAL)} values. The others (faceConduit, fluxes, the ledger, backtrack) are modelled by hand and are not run against the C.`,
  'Rationals, not IEEE doubles. Rounding, the tiny-pivot cut of line 584, the 1e-6 loop test of advanceAll and the floating fabs and sqrt are not modelled. Square roots enter as numbers with their defining property.',
  'Not proved: that nested Newton converges or ends (Stage 6 proves only that an outer iterate never overshoots), that a solution exists, the trial loop\'s convergence test, faceOpen, faceSecant, limitPumps, trimDemand, the critical-flow cap, culverts, pumps and regulators, projectStages, the warm-up, quality routing, and table building (buildPipeTable, pieceV, the geometry tables). Their outputs enter the theorems only through hypotheses.',
  `F1 is measured on the ${runs.length} RASPIPE runs in the swmm5-raspipe repository and F2 on one deck with ponding added. F3 is a reading of the code, shown on one deck. No field data.`,
  'raspipe.c was written by the same AI that wrote these proofs. The proofs are checked by the Lean kernel and the cross-checks by running the C, but the choice of what to model, and the reading of the code behind each model, have not been checked by a person.',
  'The theorems describe build 239a0d3a930f, the code before the fixes. The fixes are checked by running the engine, not by new theorems.',
];

const doc = new Document({
  creator: 'Robert Dickinson',
  title: 'SWMM5 RASPIPE code in Lean 4: findings',
  styles: {
    default: { document: { run: { font: FONT, size: 21 } } },
    paragraphStyles: [
      { id: 'Title', name: 'Title', basedOn: 'Normal', run: { font: FONT, size: 36, bold: true, color: '1E3A5F' }, paragraph: { spacing: { before: 0, after: 120 }, keepNext: true } },
      { id: 'Heading1', name: 'Heading 1', basedOn: 'Normal', next: 'Normal', quickFormat: true, run: { font: FONT, size: 28, bold: true, color: '1E3A5F' }, paragraph: { spacing: { before: 300, after: 120 }, keepNext: true, outlineLevel: 0 } },
      { id: 'Heading2', name: 'Heading 2', basedOn: 'Normal', next: 'Normal', quickFormat: true, run: { font: FONT, size: 24, bold: true, color: '1E3A5F' }, paragraph: { spacing: { before: 240, after: 100 }, keepNext: true, outlineLevel: 1 } },
    ],
  },
  numbering: { config: [{ reference: 'bullets', levels: [{ level: 0, format: LevelFormat.BULLET, text: '•', alignment: AlignmentType.LEFT, style: { paragraph: { indent: { left: 540, hanging: 270 } } } }] }] },
  sections: [{
    properties: { page: { size: { width: 12240, height: 15840 }, margin: { top: 1440, bottom: 1440, left: 1440, right: 1440 } } },
    children: [
      new Paragraph({ heading: HeadingLevel.TITLE, children: [new TextRun('Lean 4 proofs about the SWMM5 RASPIPE code')] }),
      p([new TextRun({ text: 'Robert (Bob) Dickinson · December 2026', color: '475569' })]),
      h1('Summary'),
      ...summary,
      findingsTable,
      h1('What was proved'),
      stageTable,
      figure,
      caption,
      h1('Findings'),
      ...F1, ...F2, ...F3,
      h1('The Lean models against the compiled C'),
      p('crosscheck/c_vs_lean/extract.sh copies tabAlloc, tabSplit, tabFind, cellV, the whole sparse LDU (mdOrder, ldlSymbolic, ldlNumeric, ldlSolve) and the step choice of advanceAll out of raspipe.c by line number, unchanged, and records the source\'s SHA-256 (84a582dfa7381190…). harness.c runs them, Compare.lean runs the Lean models on the same inputs in exact rationals, and run_compare.py generates the cases as binary fractions, so C reads them exactly, and compares with a relative tolerance of 1e-9. The smallest pivot minus its column bound over all 2,271 pivots is exactly 0.'),
      cxTable,
      gap(),
      p('mutate.sh is the control. Each of four one-line changes to the extracted C is caught. The change to the binary search moves interval indices but no volume, because the volume is continuous at break points, as cellVAt_end says.'),
      mutTable,
      h1('What this does not show'),
      ...limits.map((t) => bullet(t)),
      h1('Reproduce'),
      ...codeBlock([
        'lake build                    # leanprover/lean4:v4.37.0-rc2, about 8 s clean',
        'lake env lean Audit.lean      # axioms: propext, Classical.choice, Quot.sound',
        'cd crosscheck/c_vs_lean && ./extract.sh <swmm5-raspipe>/src/solver/raspipe.c',
        'gcc -O0 -ffp-contract=off -o harness harness.c -lm',
        'python3 run_compare.py 1000 && ./mutate.sh',
        'python3 crosscheck/booking/booking_check.py <swmm5-raspipe>',
        'python3 crosscheck/node_tail/tail_check.py <swmm5-raspipe>',
        'python3 crosscheck/figure.py && node docs/build_findings.js',
      ]),
      h1('Sources'),
      bullet('SWMM5 RASPIPE, engine 1.3 build 239a0d3a930f: github.com/SWMMBobSWMM6/swmm5-raspipe (src/solver/raspipe.c; EPA files in epa-5.2.4-to-raspipe.patch; test decks in tests/v and hecras/decks).'),
      bullet('EPA SWMM 5.2.4, routing.c and massbal.c: github.com/USEPA/Stormwater-Management-Model.'),
      bullet('hecras1d-lean, the companion proof of the published HEC-RAS pipe network method, December 2026.'),
      h1('Use of AI'),
      p('This work was done with Claude, Anthropic\'s AI model, in December 2026, under the direction of Robert (Bob) Dickinson, who asked for a Lean proof of the SWMM5 RASPIPE code after the one of HEC\'s published method. Claude chose the functions and theorems, wrote all the Lean code, the C harness, the Python cross-checks and the figure, found the three findings, and wrote this document. It also wrote the fixes for F2 and F3 and the tests behind them, which Bob merged into swmm5-raspipe. raspipe.c itself was also written by Claude, in November 2026, so the code and the proofs share an author. The Lean kernel checks every proof mechanically, and the cross-check numbers come from running the C and the engine; those checks are what keep this from being self-grading. Whether each Lean model matches the C it names rests on Claude\'s reading of the code, except for the four models run against the compiled C, and no person has yet checked that reading. Bob is responsible for what is published.'),
    ],
  }],
});

Packer.toBuffer(doc).then((buf) => {
  const out = path.join(ROOT, 'docs', 'RASPIPE-Lean-Findings.docx');
  fs.writeFileSync(out, buf);
  console.log('wrote', out);
});
