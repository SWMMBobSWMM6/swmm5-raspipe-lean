import RasPipeLean.S2_TabFind

/-!
# Stage 3. The face laws in `faceConduit` and `faceFlow`

`raspipe.c` lines 941 to 963 solve the momentum equation of a face for the
velocity `u`, given `B`, everything known (old velocity and the head
difference times `g dt / dx`), and the friction coefficient `cf`:

```c
if (f->I > 0.0)                    // full equations
{
    s = sqrt(f->I * f->I + 4.0 * dt * cf * fabs(B));
    u = 2.0 * B / (f->I + s);
    dudB = 1.0 / s;
}
else                               // diffusion wave: Manning, exactly
{
    B0 = GRAVITY * dt * SLOPE0;
    s  = sqrt(1.0 / (dt * cf));
    if (fabs(B) >= B0) { u = SGN(B) * s * sqrt(fabs(B)); dudB = 0.5 * s / sqrt(fabs(B)); }
    else               { dudB = s / sqrt(B0); u = dudB * B; }
}
```

Square roots are not rationals, so each theorem takes a number `s` together
with the fact that defines it (`s ≥ 0`, `s² = ...`), or a square-root
function with its two defining properties. Proved:

* full equations: `u = 2B/(I + s)` solves `u (I + dt cf |u|) = B` exactly, has
  the sign of `B`, is never larger than `|B|/I`, and `dudB = 1/s` is its exact
  derivative (`implicit_friction_exact`, `implicit_friction_deriv`);
* diffusion wave: `u = sgn(B) s √|B|` balances friction exactly,
  `dt cf u|u| = B` (`dw_manning_exact`); the linear piece below `B0` meets it at
  `B0` (`dw_glue`); and the whole law never decreases in `B` (`dw_mono`);
* `faceFlow` (lines 601 to 618), with the one-way clip, never decreases with
  the upstream level and never increases with the downstream level
  (`faceFlow_mono_L`, `faceFlow_mono_R`); this is what Stage 6 needs;
* the cap on the wetted-area term (line 1011) never lets the linearized flow
  turn around before the upstream cell drains (`G_cap_no_reversal`).
-/

namespace RasPipe

/-- `fabs`. -/
def absR (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absR_nonneg (x : Rat) : 0 ≤ absR x := by unfold absR; split <;> grind

/-! ### Full equations: implicit friction -/

/-- For `B ≥ 0`. -/
theorem implicit_friction_pos (I a B s : Rat) (hI : 0 < I) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hs : 0 ≤ s) (hss : s * s = I * I + 4 * a * B) :
    2 * B / (I + s) * (I + a * (2 * B / (I + s))) = B ∧ 0 ≤ 2 * B / (I + s) ∧
    I * (2 * B / (I + s)) ≤ B ∧ I + 2 * a * (2 * B / (I + s)) = s := by
  have hIs : 0 < I + s := by grind
  have hne : I + s ≠ 0 := by grind
  have hu : (I + s) * (2 * B / (I + s)) = 2 * B := mul_div_cancel'' hne
  have hsI : I ≤ s := by
    rcases (show I ≤ s ∨ s < I by grind) with h | h
    · exact h
    · have h1 := mul_le_mul_left' (Rat.le_of_lt h) hs
      have h2 := mul_lt_mul_right' h hI
      have : 0 ≤ 4 * a * B := mul_nonneg' (mul_nonneg' (by grind) ha) hB
      grind
  have h2au : I + 2 * a * (2 * B / (I + s)) = s := by
    rcases Rat.mul_eq_zero.mp (show (I + s) * ((I + 2 * a * (2 * B / (I + s))) - s) = 0 by grind)
      with h | h
    · grind
    · grind
  have hu0 : 0 ≤ 2 * B / (I + s) := div_nonneg' (by grind) hIs
  refine ⟨?_, hu0, ?_, h2au⟩
  · have : I + a * (2 * B / (I + s)) = (I + s) / 2 := by grind
    rw [this]; grind
  · have : I * (2 * B / (I + s)) ≤ s * (2 * B / (I + s)) := mul_le_mul_right' hsI hu0
    grind

/-- **The full-equation velocity is the exact implicit-friction solution**:
`u (I + dt cf |u|) = B` for `u = 2B/(I + s)`, with `u` of the same sign as `B`
and no larger than `|B| / I`. Friction slows the flow and can never reverse it. -/
theorem implicit_friction_exact (I a B s : Rat) (hI : 0 < I) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hss : s * s = I * I + 4 * a * absR B) :
    2 * B / (I + s) * (I + a * absR (2 * B / (I + s))) = B ∧
    0 ≤ 2 * B / (I + s) * B ∧ I * absR (2 * B / (I + s)) ≤ absR B := by
  have hne : I + s ≠ 0 := by grind
  by_cases hB : 0 ≤ B
  · have hab : absR B = B := by unfold absR; rw [ite_pos' hB]
    rw [hab] at hss
    obtain ⟨h1, h2, h3, _⟩ := implicit_friction_pos I a B s hI ha hB hs hss
    have hau : absR (2 * B / (I + s)) = 2 * B / (I + s) := by unfold absR; rw [ite_pos' h2]
    rw [hau, hab]
    exact ⟨h1, mul_nonneg' h2 hB, h3⟩
  · have hab : absR B = -B := by unfold absR; rw [ite_neg' hB]
    rw [hab] at hss
    obtain ⟨h1, h2, h3, _⟩ := implicit_friction_pos I a (-B) s hI ha (by grind) hs hss
    have hu : 2 * B / (I + s) = -(2 * (-B) / (I + s)) := by grind
    have hau : absR (2 * B / (I + s)) = 2 * (-B) / (I + s) := by
      unfold absR; rw [hu]
      by_cases h0 : 2 * (-B) / (I + s) = 0
      · rw [h0]; simp
      · rw [ite_neg' (by grind)]; grind
    rw [hau, hab, hu]
    refine ⟨by grind, ?_, h3⟩
    have := mul_nonneg' h2 (show 0 ≤ -B by grind); grind

/-- `dudB = 1/s` is the exact derivative: implicit differentiation of
`u (I + a u) = B` gives `du/dB = 1/(I + 2 a u)`, and `I + 2 a u = s`. -/
theorem implicit_friction_deriv (I a B s : Rat) (hI : 0 < I) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hs : 0 ≤ s) (hss : s * s = I * I + 4 * a * B) :
    I + 2 * a * (2 * B / (I + s)) = s :=
  (implicit_friction_pos I a B s hI ha hB hs hss).2.2.2

/-! ### Diffusion wave: Manning, exactly -/

/-- A square root, given by its two defining properties. -/
structure Sqrt where
  f : Rat → Rat
  nonneg : ∀ x, 0 ≤ f x
  sq : ∀ x, 0 ≤ x → f x * f x = x

theorem Sqrt.mono (r : Sqrt) {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : r.f x ≤ r.f y := by
  rcases (show r.f x ≤ r.f y ∨ r.f y < r.f x by grind) with h | h
  · exact h
  · have h1 := r.sq x hx
    have h2 := r.sq y (by grind)
    have h3 := mul_lt_mul_right' h (show 0 < r.f x by have := r.nonneg y; grind)
    have h4 := mul_le_mul_left' (Rat.le_of_lt h) (r.nonneg y)
    grind

theorem Sqrt.pos (r : Sqrt) {x : Rat} (hx : 0 < x) : 0 < r.f x := by
  have h1 := r.sq x (by grind)
  have h2 := r.nonneg x
  rcases (show r.f x = 0 ∨ 0 < r.f x by grind) with h | h
  · rw [h] at h1; grind
  · exact h

/-- **Diffusion wave balances friction exactly.** With `s² = 1/(dt cf)` and
`|B| ≥ B0`, `u = sgn(B) s √|B|` gives `dt cf u |u| = B`: the friction slope
equals the water surface slope. -/
theorem dw_manning_exact (r : Sqrt) (a B : Rat) (s : Rat) (hs : 0 ≤ s)
    (hss : s * s * a = 1) :
    (0 ≤ B → a * (s * r.f B) * absR (s * r.f B) = B) ∧
    (B < 0 → a * (-(s * r.f (-B))) * absR (-(s * r.f (-B))) = B) := by
  constructor
  · intro hB
    have h0 : 0 ≤ s * r.f B := mul_nonneg' hs (r.nonneg B)
    have hab : absR (s * r.f B) = s * r.f B := by unfold absR; rw [ite_pos' h0]
    rw [hab]
    have := r.sq B hB
    have e : a * (s * r.f B) * (s * r.f B) = (s * s * a) * (r.f B * r.f B) := by grind
    rw [e, hss, this]; grind
  · intro hB
    have h0 : 0 ≤ s * r.f (-B) := mul_nonneg' hs (r.nonneg (-B))
    have hab : absR (-(s * r.f (-B))) = s * r.f (-B) := by
      unfold absR
      by_cases hz : s * r.f (-B) = 0
      · rw [hz]; simp
      · rw [ite_neg' (by grind)]; grind
    rw [hab]
    have := r.sq (-B) (by grind)
    have e : a * (-(s * r.f (-B))) * (s * r.f (-B)) = -((s * s * a) * (r.f (-B) * r.f (-B))) := by
      grind
    rw [e, hss, this]; grind

/-- The diffusion-wave law of lines 950 to 963, with `B0 > 0`. -/
def uDW (r : Sqrt) (s B0 B : Rat) : Rat :=
  if B0 ≤ absR B then (if 0 ≤ B then s * r.f B else -(s * r.f (-B)))
  else (s / r.f B0) * B

/-- The two pieces meet at `|B| = B0`. -/
theorem dw_glue (r : Sqrt) (s B0 : Rat) (hB0 : 0 < B0) :
    (s / r.f B0) * B0 = s * r.f B0 := by
  have h1 := r.sq B0 (by grind)
  have h2 := r.pos hB0
  have : r.f B0 ≠ 0 := by grind
  have e : B0 = r.f B0 * r.f B0 := h1.symm
  rw [e]; grind

theorem uDW_low (r : Sqrt) (s B0 B : Rat) (hB0 : 0 < B0) (h : B ≤ -B0) :
    uDW r s B0 B = -(s * r.f (-B)) := by
  unfold uDW absR
  rw [ite_neg' (show ¬ 0 ≤ B by grind), ite_pos' (show B0 ≤ -B by grind), ite_neg' (by grind)]

theorem uDW_high (r : Sqrt) (s B0 B : Rat) (h : B0 ≤ B) (hB0 : 0 < B0) :
    uDW r s B0 B = s * r.f B := by
  unfold uDW absR
  rw [ite_pos' (show 0 ≤ B by grind), ite_pos' h, ite_pos' (show 0 ≤ B by grind)]

theorem uDW_mid (r : Sqrt) (s B0 B : Rat) (h1 : -B0 < B) (h2 : B < B0) :
    uDW r s B0 B = (s / r.f B0) * B := by
  unfold uDW absR
  by_cases h : 0 ≤ B
  · rw [ite_pos' h, ite_neg' (by grind)]
  · rw [ite_neg' h, ite_neg' (by grind)]

/-- **The diffusion-wave law never decreases**: a larger head drop never gives
less velocity, so the face conductance `C = barrels A gdx θ dudB` is never
negative. -/
theorem dw_mono (r : Sqrt) (s B0 : Rat) (hs : 0 ≤ s) (hB0 : 0 < B0) {B B' : Rat}
    (h : B ≤ B') : uDW r s B0 B ≤ uDW r s B0 B' := by
  have g := dw_glue r s B0 hB0
  have fpos := r.pos hB0
  have k0 : 0 ≤ s / r.f B0 := div_nonneg' hs fpos
  have sf0 : 0 ≤ s * r.f B0 := mul_nonneg' hs (r.nonneg B0)
  -- each piece, bounded by its values at the glue points
  have lowB : ∀ X, X ≤ -B0 → -(s * r.f (-X)) ≤ -(s * r.f B0) := by
    intro X hX
    have := mul_le_mul_left' (r.mono (show 0 ≤ B0 by grind) (show B0 ≤ -X by grind)) hs
    grind
  have highB : ∀ X, B0 ≤ X → s * r.f B0 ≤ s * r.f X := by
    intro X hX
    exact mul_le_mul_left' (r.mono (show 0 ≤ B0 by grind) hX) hs
  have midB : ∀ X, -B0 ≤ X → X ≤ B0 →
      -(s * r.f B0) ≤ (s / r.f B0) * X ∧ (s / r.f B0) * X ≤ s * r.f B0 := by
    intro X h1 h2
    have a1 := mul_le_mul_left' h1 k0
    have a2 := mul_le_mul_left' h2 k0
    constructor <;> grind
  rcases (show B ≤ -B0 ∨ (-B0 < B ∧ B < B0) ∨ B0 ≤ B by grind) with c | c | c <;>
  rcases (show B' ≤ -B0 ∨ (-B0 < B' ∧ B' < B0) ∨ B0 ≤ B' by grind) with d | d | d
  · rw [uDW_low r s B0 B hB0 c, uDW_low r s B0 B' hB0 d]
    have := mul_le_mul_left' (r.mono (show 0 ≤ -B' by grind) (show -B' ≤ -B by grind)) hs
    grind
  · rw [uDW_low r s B0 B hB0 c, uDW_mid r s B0 B' d.1 d.2]
    have := lowB B c; have := midB B' (by grind) (by grind); grind
  · rw [uDW_low r s B0 B hB0 c, uDW_high r s B0 B' d hB0]
    have := lowB B c; have := highB B' d; grind
  · grind
  · rw [uDW_mid r s B0 B c.1 c.2, uDW_mid r s B0 B' d.1 d.2]
    exact mul_le_mul_left' h k0
  · rw [uDW_mid r s B0 B c.1 c.2, uDW_high r s B0 B' d hB0]
    have := midB B (by grind) (by grind); have := highB B' d; grind
  · grind
  · grind
  · rw [uDW_high r s B0 B c hB0, uDW_high r s B0 B' d hB0]
    exact mul_le_mul_left' (r.mono (by grind) h) hs

/-! ### `faceFlow`: the clipped linear face law -/

/-- Lines 607 to 617: `x = Q0 + a etaL - b etaR`, set to 0 if it would run
against a one-way face. `dir` is `0`, `+1` (L to R only) or `-1`. -/
def faceFlow (Q0 a b : Rat) (dir : Int) (etaL etaR : Rat) : Rat :=
  let x := Q0 + a * etaL - b * etaR
  if (dir > 0 ∧ x < 0) ∨ (dir < 0 ∧ x > 0) then 0 else x

/-- Raising the upstream level never lowers the face flow. -/
theorem faceFlow_mono_L (Q0 a b : Rat) (dir : Int) (ha : 0 ≤ a) {l l' : Rat} (h : l ≤ l')
    (r : Rat) : faceFlow Q0 a b dir l r ≤ faceFlow Q0 a b dir l' r := by
  have hx := mul_le_mul_left' h ha
  unfold faceFlow; simp only
  split <;> split <;> grind

/-- Raising the downstream level never raises the face flow. -/
theorem faceFlow_mono_R (Q0 a b : Rat) (dir : Int) (hb : 0 ≤ b) (l : Rat) {r r' : Rat}
    (h : r ≤ r') : faceFlow Q0 a b dir l r' ≤ faceFlow Q0 a b dir l r := by
  have hx := mul_le_mul_left' h hb
  unfold faceFlow; simp only
  split <;> split <;> grind

/-! ### The cap on the wetted-area term -/

/-- Line 1011: `G = MIN(G, fabs(Q) / MAX(up - f->z, DRYDEPTH))`. With that cap the
upstream part of the linearized flow, `Q + G (eta - up)`, stays at or above zero
for every upstream level down to the face crest `z`: the tangent cannot turn
the flow around before the upstream cell drains. -/
theorem G_cap_no_reversal (Q G up z eta : Rat) (hG : 0 ≤ G)
    (hcap : G * (up - z) ≤ Q) (heta : z ≤ eta) :
    0 ≤ Q + G * (eta - up) := by
  have : G * (up - eta) ≤ G * (up - z) := mul_le_mul_left' (by grind) hG
  grind

/-- The conductance `C = barrels A gdx θ dudB` of line 964 is never negative,
so every face has `a, b ≥ 0` (lines 1066 to 1071 add `G ≥ 0` to one side). -/
theorem conductance_nonneg (barrels A gdx theta dudB G : Rat) (h1 : 0 ≤ barrels)
    (h2 : 0 ≤ A) (h3 : 0 ≤ gdx) (h4 : 0 ≤ theta) (h5 : 0 ≤ dudB) (hG : 0 ≤ G) :
    0 ≤ barrels * A * gdx * theta * dudB ∧ 0 ≤ barrels * A * gdx * theta * dudB + G := by
  have := mul_nonneg' (mul_nonneg' (mul_nonneg' (mul_nonneg' h1 h2) h3) h4) h5
  constructor <;> grind

end RasPipe
