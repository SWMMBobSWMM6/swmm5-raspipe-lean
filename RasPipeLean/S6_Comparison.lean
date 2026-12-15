import RasPipeLean.S5_Pivots

/-!
# Stage 6. The cell system: a comparison principle for the code's face law

The system the code solves at each trial is, for every unknown cell `i`,

  `F_i(η) = V_i(η_i) + w · outflow_i(Q(η)) - Rhs_i = 0`

(`residual`, lines 665 to 678), with stage cells held at their stage, and every
face flow `Q_f` given by `faceFlow` (Stage 3): never decreasing in the level
behind it, never increasing in the level in front of it. The flows need not be
linear or symmetric; the one-way clip and the unsymmetric wetted-area term
(`a ≠ b`) are both allowed.

**Comparison principle** (`comparison`): if `F(y) ≤ F(r)` at every unknown cell
and `y ≤ r` at every stage cell, then `V_i(y_i) ≤ V_i(r_i)` at every cell. The
proof weights each cell by `[y_i > r_i]` and uses Tellegen's identity; every
face term has the right sign because the face law is monotone.

Consequences, for the code:

* `volumes_unique`: any two solutions hold the same volume in every cell.
  The comment on `plainNewton` (line 682) says "the solution of the system is
  unique, so any iterate that closes the volume balance is the answer". The
  volumes are unique; the levels are unique wherever the table strictly
  increases (`levels_unique_where_strict`), which in RASPIPE means every manhole
  cell (its shaft has at least `MIN_SURFAREA` of plan area) and every cell below
  its crown, but not a full pipe cell with flat table, as the `SEALAREA` comment
  (line 804) itself says.
* `nested_outer_bracket`: an outer iterate of the nested Newton, a solution of
  the system with `V2` frozen as a tangent at any point `x`, never holds more
  water than the solution, in any cell, from any start. This is why the
  code's start (lines 753 to 761: the previous level, capped at the elevation
  where the plan area first narrows) is safe.
-/

namespace RasPipe

/-- The residual of line 673, with the face flows `q f ηL ηR`. -/
def resid (n : Net) (V : Nat → Rat → Rat) (w : Rat) (q : Nat → Rat → Rat → Rat)
    (Rhs η : Nat → Rat) (i : Nat) : Rat :=
  V i (η i) + w * outflow n (fun f => q f (η (n.fr f)) (η (n.to f))) i - Rhs i

/-- A monotone face law, as `faceFlow` is. -/
def MonoFaces (q : Nat → Rat → Rat → Rat) : Prop :=
  (∀ f l l' r, l ≤ l' → q f l r ≤ q f l' r) ∧ (∀ f l r r', r ≤ r' → q f l r' ≤ q f l r)

/-- The code's faces form a monotone face law (Stage 3). -/
theorem faceFlow_monoFaces (Q0 a b : Nat → Rat) (dir : Nat → Int)
    (ha : ∀ f, 0 ≤ a f) (hb : ∀ f, 0 ≤ b f) :
    MonoFaces (fun f l r => faceFlow (Q0 f) (a f) (b f) (dir f) l r) :=
  ⟨fun f _ _ r h => faceFlow_mono_L _ _ _ _ (ha f) h r,
   fun f l _ _ h => faceFlow_mono_R _ _ _ _ (hb f) l h⟩

/-- `[y > r]`. -/
def above (y r : Rat) : Rat := if r < y then 1 else 0

theorem above_nonneg (y r : Rat) : 0 ≤ above y r := by unfold above; split <;> grind

/-- Each face term has the right sign. -/
theorem face_term_nonneg (q : Nat → Rat → Rat → Rat) (hq : MonoFaces q) (f : Nat)
    (yL yR rL rR : Rat) :
    0 ≤ (above yL rL - above yR rR) * (q f yL yR - q f rL rR) := by
  obtain ⟨hL, hR⟩ := hq
  unfold above
  by_cases a : rL < yL <;> by_cases b : rR < yR <;> simp only [a, b, ite_true, ite_false]
  · grind
  · have h1 := hL f rL yL yR (by grind)
    have h2 := hR f rL yR rR (by grind)
    grind
  · have h1 := hL f yL rL yR (by grind)
    have h2 := hR f rL rR yR (by grind)
    grind
  · grind

/-- **Comparison principle.** -/
theorem comparison (n : Net) (V : Nat → Rat → Rat) (w : Rat) (q : Nat → Rat → Rat → Rat)
    (Rhs y r : Nat → Rat) (hV : ∀ i a b, a ≤ b → V i a ≤ V i b) (hw : 0 ≤ w)
    (hq : MonoFaces q)
    (hfix : ∀ i, i < n.N → n.fixed i = true → y i ≤ r i)
    (hF : ∀ i, i < n.N → n.fixed i = false → resid n V w q Rhs y i ≤ resid n V w q Rhs r i) :
    ∀ i, i < n.N → V i (y i) ≤ V i (r i) := by
  -- the flows of the difference
  let dq : Nat → Rat := fun f => q f (y (n.fr f)) (y (n.to f)) - q f (r (n.fr f)) (r (n.to f))
  let H : Nat → Rat := fun i => above (y i) (r i)
  -- Σ H_i (F_i(y) - F_i(r)) ≤ 0
  have hsum : lsum (List.range n.N) (fun i => H i * ((V i (y i) - V i (r i)) +
      w * outflow n dq i)) ≤ 0 := by
    have := lsum_le (List.range n.N) (fun i => H i * ((V i (y i) - V i (r i)) +
        w * outflow n dq i)) (fun _ => 0) (by
      intro i hi
      have hi' := List.mem_range.mp hi
      have e : (V i (y i) - V i (r i)) + w * outflow n dq i =
          resid n V w q Rhs y i - resid n V w q Rhs r i := by
        unfold resid
        rw [show w * outflow n dq i = w * (outflow n (fun f => q f (y (n.fr f)) (y (n.to f))) i -
          outflow n (fun f => q f (r (n.fr f)) (r (n.to f))) i) by rw [outflow_sub]]
        grind
      rw [e]
      cases hfx : n.fixed i
      · have := hF i hi' hfx
        have hH := above_nonneg (y i) (r i)
        have := mul_le_mul_left' (show resid n V w q Rhs y i - resid n V w q Rhs r i ≤ 0 by grind) hH
        show H i * _ ≤ 0
        simp only [H]; grind
      · have := hfix i hi' hfx
        have hH : H i = 0 := by simp only [H, above]; rw [ite_neg' (by grind)]
        rw [hH]; grind)
    rw [lsum_zero] at this; exact this
  -- split it into the volume part and the face part
  have hsplit : lsum (List.range n.N) (fun i => H i * ((V i (y i) - V i (r i)) +
      w * outflow n dq i)) = lsum (List.range n.N) (fun i => H i * (V i (y i) - V i (r i))) +
      w * lsum (List.range n.N) (fun i => H i * outflow n dq i) := by
    rw [← lsum_mul_left, ← lsum_add]; apply lsum_congr; intro i _; grind
  have hface : 0 ≤ lsum (List.range n.N) (fun i => H i * outflow n dq i) := by
    rw [← tellegen n H dq]
    apply lsum_nonneg; intro f _
    exact face_term_nonneg q hq f _ _ _ _
  have hvol : ∀ i ∈ List.range n.N, 0 ≤ H i * (V i (y i) - V i (r i)) := by
    intro i _
    simp only [H, above]
    by_cases h : r i < y i
    · rw [ite_pos' h]; have := hV i (r i) (y i) (by grind); grind
    · rw [ite_neg' h]; grind
  have hvsum : lsum (List.range n.N) (fun i => H i * (V i (y i) - V i (r i))) = 0 := by
    have := lsum_nonneg _ _ hvol
    have := mul_nonneg' hw hface
    grind
  intro i hi
  have h0 := lsum_nonneg_eq_zero _ _ hvol hvsum i (List.mem_range.mpr hi)
  by_cases h : r i < y i
  · simp only [H, above] at h0; rw [ite_pos' h] at h0; grind
  · exact hV i (y i) (r i) (by grind)

/-- **Volumes are unique**: two solutions with the same stages hold the same
volume in every cell. -/
theorem volumes_unique (n : Net) (V : Nat → Rat → Rat) (w : Rat) (q : Nat → Rat → Rat → Rat)
    (Rhs y r : Nat → Rat) (hV : ∀ i a b, a ≤ b → V i a ≤ V i b) (hw : 0 ≤ w)
    (hq : MonoFaces q) (hfix : ∀ i, i < n.N → n.fixed i = true → y i = r i)
    (hy : ∀ i, i < n.N → n.fixed i = false → resid n V w q Rhs y i = 0)
    (hr : ∀ i, i < n.N → n.fixed i = false → resid n V w q Rhs r i = 0) :
    ∀ i, i < n.N → V i (y i) = V i (r i) := by
  intro i hi
  have a := comparison n V w q Rhs y r hV hw hq (fun j hj hf => by rw [hfix j hj hf]; grind)
    (fun j hj hf => by rw [hy j hj hf, hr j hj hf]; grind) i hi
  have b := comparison n V w q Rhs r y hV hw hq (fun j hj hf => by rw [hfix j hj hf]; grind)
    (fun j hj hf => by rw [hy j hj hf, hr j hj hf]; grind) i hi
  grind

/-- Levels are unique in every cell whose table strictly increases over the
levels in question. -/
theorem levels_unique_where_strict (n : Net) (V : Nat → Rat → Rat) (w : Rat)
    (q : Nat → Rat → Rat → Rat) (Rhs y r : Nat → Rat) (hV : ∀ i a b, a ≤ b → V i a ≤ V i b)
    (hw : 0 ≤ w) (hq : MonoFaces q) (hfix : ∀ i, i < n.N → n.fixed i = true → y i = r i)
    (hy : ∀ i, i < n.N → n.fixed i = false → resid n V w q Rhs y i = 0)
    (hr : ∀ i, i < n.N → n.fixed i = false → resid n V w q Rhs r i = 0)
    (i : Nat) (hi : i < n.N) (lo : Rat) (hs : ∀ a b, lo ≤ a → a < b → V i a < V i b)
    (h1 : lo ≤ y i) (h2 : lo ≤ r i) : y i = r i := by
  have e := volumes_unique n V w q Rhs y r hV hw hq hfix hy hr i hi
  rcases (show y i < r i ∨ y i = r i ∨ r i < y i by grind) with c | c | c
  · have := hs _ _ h1 c; grind
  · exact c
  · have := hs _ _ h2 c; grind

/-- The outer-loop system of the nested Newton (lines 776 to 801): `V2` frozen as
its tangent at `x`, with value `V2x` and slope `T2x`. -/
def residOuter (n : Net) (V1 : Nat → Rat → Rat) (V2x T2x x : Nat → Rat) (w : Rat)
    (q : Nat → Rat → Rat → Rat) (Rhs η : Nat → Rat) (i : Nat) : Rat :=
  V1 i (η i) - (V2x i + T2x i * (η i - x i)) +
    w * outflow n (fun f => q f (η (n.fr f)) (η (n.to f))) i - Rhs i

/-- **The outer iterate never overshoots**, in any cell, from any start `x`:
if `y` solves the outer system and `r` the true one, `V(y) ≤ V(r)`. -/
theorem nested_outer_bracket (n : Net) (V V1 V2 : Nat → Rat → Rat) (V2x T2x x : Nat → Rat)
    (w : Rat) (q : Nat → Rat → Rat → Rat) (Rhs y r : Nat → Rat)
    (hV : ∀ i a b, a ≤ b → V i a ≤ V i b) (hw : 0 ≤ w) (hq : MonoFaces q)
    (hsplit : ∀ i z, V i z = V1 i z - V2 i z)
    (htan : ∀ i z, V2x i + T2x i * (z - x i) ≤ V2 i z)
    (hfix : ∀ i, i < n.N → n.fixed i = true → y i = r i)
    (hy : ∀ i, i < n.N → n.fixed i = false → residOuter n V1 V2x T2x x w q Rhs y i = 0)
    (hr : ∀ i, i < n.N → n.fixed i = false → resid n V w q Rhs r i = 0) :
    ∀ i, i < n.N → V i (y i) ≤ V i (r i) := by
  apply comparison n V w q Rhs y r hV hw hq (fun j hj hf => by rw [hfix j hj hf]; grind)
  intro j hj hf
  have h1 := hy j hj hf
  have h2 := hr j hj hf
  have h3 := htan j (y j)
  have h4 := hsplit j (y j)
  unfold residOuter at h1
  unfold resid
  unfold resid at h2
  grind

end RasPipe
