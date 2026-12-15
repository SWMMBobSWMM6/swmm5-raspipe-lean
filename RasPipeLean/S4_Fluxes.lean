import RasPipeLean.S3_FaceLaw

/-!
# Stage 4. `fluxes`: the matrix the code assembles is a Z-matrix with
# nonnegative column sums

`raspipe.c` lines 620 to 654. For every face, `faceFlow` gives
`Q = Q0 + a etaL - b etaR` with `a, b ≥ 0` (Stage 3). `fluxes` adds `w Q`
(`w = dt θ`) to the residual of cell `L` and subtracts it from cell `R`, and
puts the derivatives in the matrix:

```c
Res[f->L] += x;           Res[f->R] -= x;
Etap[f->L] += w * aa;     Etap[f->R] += w * bb;      // diagonal
...  Axu/Axl  -= w * bb   (row L, column R),   -= w * aa   (row R, column L)
```

The diagonal is then `p + Etap` with `p ≥ 0` the plan area (plain Newton,
line 716) or `max(t1 - t2, SEALAREA)` (nested Newton, line 808). The off-diagonal
entries exist only between two different unknown cells (line 1730).

Here the network type and Tellegen's identity are the ones of hecras1d-lean
and epanet23-lean. The matrix is written as the diagonal of plan areas plus one
small matrix per face, exactly the entries the loop above adds. Proved:
every off-diagonal entry is `≤ 0` (`jac_offdiag_nonpos`) and every column of
unknowns sums to at least its plan area (`jac_colsum_ge`). That is the
"unsymmetric M-matrix" the header of `raspipe.c` claims, in the form Stage 5
needs. And summed over all cells the face terms of the residual cancel
(`total_outflow_zero`): the solve can only move water across the boundary.
-/

namespace RasPipe

/-- A network of cells `0..N-1` and faces `0..M-1`. Cells marked `fixed`
carry a stage boundary condition. -/
structure Net where
  N  : Nat
  M  : Nat
  fr : Nat → Nat
  to : Nat → Nat
  hfr : ∀ k, k < M → fr k < N
  hto : ∀ k, k < M → to k < N
  fixed : Nat → Bool

/-- Net outflow from cell `i`: `Σ_k q_k ([fr k = i] - [to k = i])`. -/
def outflow (n : Net) (q : Nat → Rat) (i : Nat) : Rat :=
  lsum (List.range n.M) (fun k =>
    q k * ((if n.fr k = i then 1 else 0) - (if n.to k = i then 1 else 0)))

/-- Tellegen's identity: for any cell values `x` and face flows `q`,
`Σ_k (x(fr k) - x(to k)) q_k = Σ_i x_i · outflow_i(q)`. -/
theorem tellegen (n : Net) (x q : Nat → Rat) :
    lsum (List.range n.M) (fun k => (x (n.fr k) - x (n.to k)) * q k) =
    lsum (List.range n.N) (fun i => x i * outflow n q i) := by
  unfold outflow
  have step1 : lsum (List.range n.N) (fun i => x i *
      lsum (List.range n.M) (fun k =>
        q k * ((if n.fr k = i then 1 else 0) - (if n.to k = i then 1 else 0)))) =
      lsum (List.range n.N) (fun i => lsum (List.range n.M) (fun k =>
        q k * ((if n.fr k = i then x i else 0) - (if n.to k = i then x i else 0)))) := by
    apply lsum_congr; intro i _
    rw [← lsum_mul_left]; apply lsum_congr; intro k _
    by_cases h1 : n.fr k = i <;> by_cases h2 : n.to k = i <;> simp [h1, h2] <;> grind
  rw [step1, lsum_comm]
  apply lsum_congr; intro k hk
  have hk' : k < n.M := List.mem_range.mp hk
  rw [lsum_mul_left, lsum_sub,
      lsum_range_indicator n.N (n.fr k) (n.hfr k hk') x,
      lsum_range_indicator n.N (n.to k) (n.hto k hk') x]
  grind

/-- Summed over all cells, face flows cancel. -/
theorem total_outflow_zero (n : Net) (q : Nat → Rat) :
    lsum (List.range n.N) (fun i => outflow n q i) = 0 := by
  have h := tellegen n (fun _ => 1) q
  have h1 : lsum (List.range n.N) (fun i => (fun _ => (1 : Rat)) i * outflow n q i) =
      lsum (List.range n.N) (fun i => outflow n q i) := by
    apply lsum_congr; intro i _; grind
  have h2 : lsum (List.range n.M) (fun k => ((fun _ => (1 : Rat)) (n.fr k) -
      (fun _ => (1 : Rat)) (n.to k)) * q k) = 0 := by
    rw [lsum_congr _ _ (fun _ => 0)]
    · exact lsum_zero _
    · intro k _; grind
  rw [← h1, ← h]; exact h2

theorem outflow_sub (n : Net) (q q' : Nat → Rat) (i : Nat) :
    outflow n q i - outflow n q' i = outflow n (fun k => q k - q' k) i := by
  unfold outflow; rw [← lsum_sub]; apply lsum_congr; intro k _; grind


/-! ### The Jacobian of the cell equations -/

/-- `[c]` as a number. -/
def ind (c : Prop) [Decidable c] : Rat := if c then 1 else 0

/-- What face `f` adds to the matrix (lines 637 to 651): `w a` and `w b` on the
diagonals of its two cells, and, only if the cells differ and both are
unknowns, `-w b` at (L, R) and `-w a` at (R, L). -/
def faceJac (n : Net) (w : Rat) (a b : Nat → Rat) (f i j : Nat) : Rat :=
  w * (ind (i = n.fr f ∧ j = n.fr f) * a f + ind (i = n.to f ∧ j = n.to f) * b f
      - ind (i = n.fr f ∧ j = n.to f ∧ n.fr f ≠ n.to f ∧ n.fixed (n.fr f) = false ∧
             n.fixed (n.to f) = false) * b f
      - ind (i = n.to f ∧ j = n.fr f ∧ n.fr f ≠ n.to f ∧ n.fixed (n.fr f) = false ∧
             n.fixed (n.to f) = false) * a f)

/-- The full matrix: plan area `P i` on the diagonal plus every face. -/
def jac (n : Net) (P : Nat → Rat) (w : Rat) (a b : Nat → Rat) (i j : Nat) : Rat :=
  ind (i = j) * P i + lsum (List.range n.M) (fun f => faceJac n w a b f i j)

/-- Sum of column `j` over the unknown cells. -/
def colsum (n : Net) (P : Nat → Rat) (w : Rat) (a b : Nat → Rat) (j : Nat) : Rat :=
  lsum (List.range n.N) (fun i => ind (n.fixed i = false) * jac n P w a b i j)

theorem ind_nonneg (c : Prop) [Decidable c] : 0 ≤ ind c := by unfold ind; split <;> grind
theorem ind_le_one (c : Prop) [Decidable c] : ind c ≤ 1 := by unfold ind; split <;> grind

/-- **Off-diagonal entries are never positive.** -/
theorem jac_offdiag_nonpos (n : Net) (P : Nat → Rat) (w : Rat) (a b : Nat → Rat)
    (hw : 0 ≤ w) (ha : ∀ f, 0 ≤ a f) (hb : ∀ f, 0 ≤ b f) {i j : Nat} (hij : i ≠ j) :
    jac n P w a b i j ≤ 0 := by
  unfold jac
  have h0 : ind (i = j) = 0 := by unfold ind; simp [hij]
  rw [h0]
  have : lsum (List.range n.M) (fun f => faceJac n w a b f i j) ≤
      lsum (List.range n.M) (fun _ => 0) := by
    apply lsum_le; intro f _
    unfold faceJac
    have e1 : ind (i = n.fr f ∧ j = n.fr f) = 0 := by
      unfold ind; rw [ite_neg' (by intro h; exact hij (h.1.trans h.2.symm))]
    have e2 : ind (i = n.to f ∧ j = n.to f) = 0 := by
      unfold ind; rw [ite_neg' (by intro h; exact hij (h.1.trans h.2.symm))]
    rw [e1, e2]
    have := mul_nonneg' (ind_nonneg (i = n.fr f ∧ j = n.to f ∧ n.fr f ≠ n.to f ∧
      n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false)) (hb f)
    have := mul_nonneg' (ind_nonneg (i = n.to f ∧ j = n.fr f ∧ n.fr f ≠ n.to f ∧
      n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false)) (ha f)
    have := mul_nonneg' hw (show 0 ≤ ind (i = n.fr f ∧ j = n.to f ∧ n.fr f ≠ n.to f ∧
      n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false) * b f +
      ind (i = n.to f ∧ j = n.fr f ∧ n.fr f ≠ n.to f ∧
      n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false) * a f by grind)
    grind
  rw [lsum_zero] at this; grind

/-- Summing `[fixed i = false] · [i = c] · X` over all cells picks out cell `c`. -/
theorem pick (n : Net) (c : Nat) (hc : c < n.N) (X : Rat) :
    lsum (List.range n.N) (fun i => ind (n.fixed i = false) * (ind (i = c) * X)) =
    ind (n.fixed c = false) * X := by
  have := lsum_range_indicator n.N c hc (fun i => ind (n.fixed i = false) * X)
  rw [← this]; apply lsum_congr; intro i _
  unfold ind; by_cases h : i = c
  · subst h; simp
  · have h' : ¬ c = i := fun h' => h h'.symm
    simp [h, h']

/-- One face's share of column `j`. -/
theorem face_colsum (n : Net) (w : Rat) (a b : Nat → Rat) (f j : Nat) (hf : f < n.M) :
    lsum (List.range n.N) (fun i => ind (n.fixed i = false) * faceJac n w a b f i j) =
    w * (ind (n.fixed (n.fr f) = false) * ind (j = n.fr f) * a f
       + ind (n.fixed (n.to f) = false) * ind (j = n.to f) * b f
       - ind (n.fixed (n.fr f) = false) * ind (j = n.to f ∧ n.fr f ≠ n.to f ∧
           n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false) * b f
       - ind (n.fixed (n.to f) = false) * ind (j = n.fr f ∧ n.fr f ≠ n.to f ∧
           n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false) * a f) := by
  have hL := n.hfr f hf
  have hR := n.hto f hf
  have split : ∀ i, ind (n.fixed i = false) * faceJac n w a b f i j =
      w * (ind (n.fixed i = false) * (ind (i = n.fr f) * (ind (j = n.fr f) * a f))
         + ind (n.fixed i = false) * (ind (i = n.to f) * (ind (j = n.to f) * b f))
         - ind (n.fixed i = false) * (ind (i = n.fr f) * (ind (j = n.to f ∧ n.fr f ≠ n.to f ∧
             n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false) * b f))
         - ind (n.fixed i = false) * (ind (i = n.to f) * (ind (j = n.fr f ∧ n.fr f ≠ n.to f ∧
             n.fixed (n.fr f) = false ∧ n.fixed (n.to f) = false) * a f))) := by
    intro i
    unfold faceJac ind
    by_cases c1 : i = n.fr f <;> by_cases c2 : i = n.to f <;> by_cases c3 : j = n.fr f <;>
      by_cases c4 : j = n.to f <;> simp [c1, c2, c3, c4] <;> grind
  rw [lsum_congr _ _ _ (fun i _ => split i), lsum_mul_left, lsum_sub, lsum_sub, lsum_add,
      pick n _ hL, pick n _ hR, pick n _ hL, pick n _ hR]
  grind

/-- **Every column of unknowns sums to at least its plan area.** For an unknown
cell `j`, the face terms in column `j` are `w a` (or `w b`) on the diagonal and
at most the same amount, negated, off it. -/
theorem jac_colsum_ge (n : Net) (P : Nat → Rat) (w : Rat) (a b : Nat → Rat)
    (hw : 0 ≤ w) (ha : ∀ f, 0 ≤ a f) (hb : ∀ f, 0 ≤ b f)
    {j : Nat} (hj : j < n.N) (hfree : n.fixed j = false) :
    P j ≤ colsum n P w a b j := by
  unfold colsum jac
  have e : ∀ i, ind (n.fixed i = false) * (ind (i = j) * P i +
      lsum (List.range n.M) (fun f => faceJac n w a b f i j)) =
      ind (n.fixed i = false) * (ind (i = j) * P j) +
      lsum (List.range n.M) (fun f => ind (n.fixed i = false) * faceJac n w a b f i j) := by
    intro i
    rw [lsum_mul_left]
    by_cases h : i = j
    · subst h; grind
    · have : ind (i = j) = 0 := by unfold ind; simp [h]
      rw [this]; grind
  rw [lsum_congr _ _ _ (fun i _ => e i), lsum_add, pick n j hj, lsum_comm]
  have hfj : ind (n.fixed j = false) = 1 := by unfold ind; simp [hfree]
  rw [hfj]
  have : 0 ≤ lsum (List.range n.M) (fun f => lsum (List.range n.N)
      (fun i => ind (n.fixed i = false) * faceJac n w a b f i j)) := by
    apply lsum_nonneg; intro f hf
    rw [face_colsum n w a b f j (List.mem_range.mp hf)]
    apply mul_nonneg' hw
    unfold ind
    by_cases c3 : j = n.fr f <;> by_cases c4 : j = n.to f <;>
      by_cases c5 : n.fixed (n.fr f) = false <;> by_cases c6 : n.fixed (n.to f) = false <;>
      by_cases c7 : n.fr f = n.to f <;>
      simp [c3, c4, c5, c6, c7] <;> (try have := ha f) <;> (try have := hb f) <;> grind
  grind

end RasPipe
