import RasPipeLean.S4_Fluxes

/-!
# Stage 5. `ldlNumeric`: elimination without pivoting never meets a negative pivot

`raspipe.c` lines 375 to 377 and 537 to 586. The comment says "The matrix is an
M-matrix, so no pivoting is needed." `ldlNumeric` eliminates the unknowns in
the minimum-degree order, skips the update when a pivot is not positive
(line 575, `if (D[i] > 0.0) ... else Lx[q] = Ux[q] = 0.0`), and zeroes a pivot
that is tiny (line 584).

In exact arithmetic this is Gaussian elimination in some order. Proved here,
for any order (any permutation of the unknowns): if every off-diagonal entry
is `≤ 0` and every column sums to at least `c ≥ 0` (Stage 4), then each
elimination step keeps both properties (`elim_step`), and so every pivot is at
least `c` (`all_pivots_ge`). For the plain Newton matrix `c = 0`: no pivot is
ever negative. For the nested Newton matrix, whose diagonal is at least
`SEALAREA = 1e-6 ft²` more than the face terms (line 808), every pivot is at
least `1e-6` (`nested_pivots_ge_sealarea`): the factorization the comment
relies on exists, whatever the order.

The tiny-pivot cut of line 584 is a floating-point safeguard and is not
modelled; see the README.
-/

namespace RasPipe

/-- Z-pattern and column sums at least `c`, over the active list `S`. -/
def ZCol (S : List Nat) (M : Nat → Nat → Rat) (c : Rat) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → M i j ≤ 0) ∧ (∀ j ∈ S, c ≤ lsum S (fun i => M i j))

/-- One elimination step on pivot `k`, with the code's rule for a pivot that
is not positive: no update (`Lx = Ux = 0`). -/
def elimStep (k : Nat) (M : Nat → Nat → Rat) (i j : Nat) : Rat :=
  if 0 < M k k then M i j - M i k * M k j / M k k else M i j

/-- The pivots met eliminating in the order `S`. -/
def pivots : List Nat → (Nat → Nat → Rat) → List Rat
  | [], _ => []
  | k :: S, M => M k k :: pivots S (elimStep k M)

theorem lsum_le_zero (S : List Nat) (f : Nat → Rat) (h : ∀ i ∈ S, f i ≤ 0) :
    lsum S f ≤ 0 := by
  have := lsum_le S f (fun _ => 0) h
  rw [lsum_zero] at this; exact this

/-- The pivot is at least the column bound. -/
theorem pivot_ge {k : Nat} {S : List Nat} {M : Nat → Nat → Rat} {c : Rat}
    (hnd : (k :: S).Nodup) (hz : ZCol (k :: S) M c) : c ≤ M k k := by
  obtain ⟨hz1, hz2⟩ := hz
  have hcol := hz2 k (by simp)
  simp only [lsum_cons] at hcol
  have hk : k ∉ S := (List.nodup_cons.mp hnd).1
  have : lsum S (fun i => M i k) ≤ 0 :=
    lsum_le_zero S _ (fun i hi => hz1 i (by simp [hi]) k (by simp)
      (by intro h; subst h; exact hk hi))
  grind

/-- **One elimination step keeps the Z-pattern and the column bound.** -/
theorem elim_step {k : Nat} {S : List Nat} {M : Nat → Nat → Rat} {c : Rat}
    (hnd : (k :: S).Nodup) (hc : 0 ≤ c) (hz : ZCol (k :: S) M c) :
    ZCol S (elimStep k M) c := by
  have hk : k ∉ S := (List.nodup_cons.mp hnd).1
  have hp := pivot_ge hnd hz
  obtain ⟨hz1, hz2⟩ := hz
  have ne : ∀ i ∈ S, i ≠ k := by intro i hi h; subst h; exact hk hi
  constructor
  · intro i hi j hj hij
    have h0 := hz1 i (by simp [hi]) j (by simp [hj]) hij
    unfold elimStep
    by_cases hpos : 0 < M k k
    · rw [ite_pos' hpos]
      have a1 := hz1 i (by simp [hi]) k (by simp) (ne i hi)
      have a2 := hz1 k (by simp) j (by simp [hj]) (fun h => ne j hj h.symm)
      have : 0 ≤ M i k * M k j := by
        have := mul_nonneg' (show 0 ≤ -M i k by grind) (show 0 ≤ -M k j by grind); grind
      have := div_nonneg' this hpos
      grind
    · rw [ite_neg' hpos]; exact h0
  · intro j hj
    have colj := hz2 j (by simp [hj])
    have colk := hz2 k (by simp)
    simp only [lsum_cons] at colj colk
    have akj := hz1 k (by simp) j (by simp [hj]) (fun h => ne j hj h.symm)
    unfold elimStep
    by_cases hpos : 0 < M k k
    · have e : lsum S (fun i => if 0 < M k k then M i j - M i k * M k j / M k k else M i j) =
          lsum S (fun i => M i j) - lsum S (fun i => M i k) * (M k j / M k k) := by
        rw [← lsum_mul_right, ← lsum_sub]; apply lsum_congr; intro i _
        rw [ite_pos' hpos]; grind
      rw [e]
      -- m = -M k j / M k k ≥ 0, and Σ_S M i k ≥ c - M k k
      have hm : 0 ≤ -(M k j / M k k) := by
        have := div_nonneg' (show 0 ≤ -M k j by grind) hpos; grind
      have h1 := mul_le_mul_left' (show c - M k k ≤ lsum S (fun i => M i k) by grind) hm
      have h2 : -(M k j / M k k) * M k k = -M k j := by
        have : M k k ≠ 0 := by grind
        grind
      have h3 := mul_nonneg' hm hc
      grind
    · have e : lsum S (fun i => if 0 < M k k then M i j - M i k * M k j / M k k else M i j) =
          lsum S (fun i => M i j) := by
        apply lsum_congr; intro i _; rw [ite_neg' hpos]
      rw [e]; grind

/-- **Every pivot is at least `c`**, eliminating in any order. -/
theorem all_pivots_ge (c : Rat) (hc : 0 ≤ c) : ∀ (S : List Nat) (M : Nat → Nat → Rat),
    S.Nodup → ZCol S M c → ∀ p ∈ pivots S M, c ≤ p := by
  intro S
  induction S with
  | nil => intro M _ _ p hp; simp [pivots] at hp
  | cons k S ih =>
    intro M hnd hz p hp
    simp only [pivots, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp; exact pivot_ge hnd hz
    · exact ih _ (List.nodup_cons.mp hnd).2 (elim_step hnd hc hz) p hp

/-! ### The code's matrices -/

theorem lsum_filter (S : List Nat) (p : Nat → Bool) (f : Nat → Rat) :
    lsum (S.filter p) f = lsum S (fun i => (if p i = true then 1 else 0) * f i) := by
  induction S with
  | nil => simp [lsum]
  | cons a S ih =>
    by_cases h : p a = true
    · simp [h, lsum, ih]
    · have h' : p a = false := by simpa using h
      simp [h', lsum, ih]; grind

theorem lsum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) (f : Nat → Rat) :
    lsum l₁ f = lsum l₂ f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [lsum, ih]
  | swap x y l => simp [lsum]; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- The unknown cells, in index order. -/
def unknowns (n : Net) : List Nat := (List.range n.N).filter (fun i => n.fixed i == false)

theorem unknowns_nodup (n : Net) : (unknowns n).Nodup :=
  (List.nodup_range).filter _

theorem mem_unknowns (n : Net) {i : Nat} : i ∈ unknowns n ↔ i < n.N ∧ n.fixed i = false := by
  unfold unknowns; simp [List.mem_filter, List.mem_range]

/-- **The code's matrix, in any elimination order, has every pivot at least
`c`**, when every plan area on the diagonal is at least `c`. -/
theorem code_pivots_ge (n : Net) (P : Nat → Rat) (w : Rat) (a b : Nat → Rat)
    (hw : 0 ≤ w) (ha : ∀ f, 0 ≤ a f) (hb : ∀ f, 0 ≤ b f) (c : Rat) (hc : 0 ≤ c)
    (hP : ∀ j, c ≤ P j) (order : List Nat) (hord : order.Perm (unknowns n)) :
    ∀ p ∈ pivots order (jac n P w a b), c ≤ p := by
  apply all_pivots_ge c hc order _ ((hord.nodup_iff).mpr (unknowns_nodup n))
  constructor
  · intro i _ j _ hij; exact jac_offdiag_nonpos n P w a b hw ha hb hij
  · intro j hj
    have hj' := (mem_unknowns n).mp (hord.subset hj)
    rw [lsum_perm hord, unknowns, lsum_filter]
    have := jac_colsum_ge n P w a b hw ha hb hj'.1 hj'.2
    unfold colsum at this
    have e : lsum (List.range n.N) (fun i => (if (n.fixed i == false) = true then 1 else 0) *
        jac n P w a b i j) = lsum (List.range n.N) (fun i => ind (n.fixed i = false) *
        jac n P w a b i j) := by
      apply lsum_congr; intro i _; unfold ind
      by_cases h : n.fixed i = false <;> simp [h]
    rw [e]; have := hP j; grind

/-- Plain Newton (line 716, diagonal `p + Etap` with `p ≥ 0`): no pivot is ever
negative. -/
theorem plain_pivots_nonneg (n : Net) (P : Nat → Rat) (w : Rat) (a b : Nat → Rat)
    (hw : 0 ≤ w) (ha : ∀ f, 0 ≤ a f) (hb : ∀ f, 0 ≤ b f) (hP : ∀ j, 0 ≤ P j)
    (order : List Nat) (hord : order.Perm (unknowns n)) :
    ∀ p ∈ pivots order (jac n P w a b), 0 ≤ p :=
  code_pivots_ge n P w a b hw ha hb 0 Rat.le_refl hP order hord

/-- `SEALAREA` (line 88), in ft². -/
def SEALAREA : Rat := 1 / 1000000

/-- **Nested Newton (line 808, diagonal `max(p1 - P2k, SEALAREA) + Etap`):
every pivot is at least `SEALAREA`**, so the factorization never stops. -/
theorem nested_pivots_ge_sealarea (n : Net) (p1 P2k : Nat → Rat) (w : Rat) (a b : Nat → Rat)
    (hw : 0 ≤ w) (ha : ∀ f, 0 ≤ a f) (hb : ∀ f, 0 ≤ b f)
    (order : List Nat) (hord : order.Perm (unknowns n)) :
    ∀ p ∈ pivots order (jac n (fun j => if p1 j - P2k j < SEALAREA then SEALAREA
        else p1 j - P2k j) w a b), SEALAREA ≤ p := by
  apply code_pivots_ge n _ w a b hw ha hb SEALAREA (by unfold SEALAREA; grind) _ order hord
  intro j; split <;> grind

end RasPipe
