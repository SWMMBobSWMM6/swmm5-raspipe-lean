import RasPipeLean.Basic

/-!
# Ramps: piecewise-linear volume tables as sums of ramps

Copied from hecras1d-lean (Stages 1 and 2), where these lemmas were proved for
HEC-RAS's published method. Here they are the bridge from the C code's table
arrays to convexity and monotonicity.

`ramp x = max(x, 0)`, `step x = [x ≥ 0]`,
`rsum n w e η = Σ_{j<n} w_j ramp(η - e_j)`, `ssum n w e η = Σ_{j<n} w_j step(η - e_j)`.
-/

namespace RasPipe


/-- `max(x, 0)`. -/
def ramp (x : Rat) : Rat := if 0 ≤ x then x else 0

/-- `[x ≥ 0]`, the slope of `ramp` (taken from the right at 0). -/
def step (x : Rat) : Rat := if 0 ≤ x then 1 else 0

theorem ramp_nonneg (x : Rat) : 0 ≤ ramp x := by
  unfold ramp; split <;> grind

theorem step_nonneg (x : Rat) : 0 ≤ step x := by
  unfold step; split <;> grind

theorem step_le_one (x : Rat) : step x ≤ 1 := by
  unfold step; split <;> grind

theorem step_mono {x y : Rat} (h : x ≤ y) : step x ≤ step y := by
  unfold step; split <;> split <;> grind

theorem ramp_mono {x y : Rat} (h : x ≤ y) : ramp x ≤ ramp y := by
  unfold ramp; split <;> split <;> grind

/-- Tangent inequality for one ramp: `ramp` is convex and `step` is a slope
of it at every point. -/
theorem ramp_tangent (x y : Rat) : ramp x + step x * (y - x) ≤ ramp y := by
  unfold ramp step
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp [hx, hy] <;> grind

/-- The increase of one ramp over `[x, y]` when no kink lies strictly
inside: if `e ≤ x` it is `y - x`, if `e ≥ y` it is `0`. Either way it is
`step (x - e) * (y - x)`. -/
theorem ramp_diff_no_kink (x y e : Rat) (hxy : x ≤ y) (he : e ≤ x ∨ y ≤ e) :
    ramp (y - e) - ramp (x - e) = step (x - e) * (y - x) := by
  unfold ramp step
  rcases he with he | he
  · have h1 : 0 ≤ x - e := by grind
    have h2 : 0 ≤ y - e := by grind
    simp [h1, h2]; grind
  · by_cases h3 : x = y
    · subst h3; grind
    · have h1 : ¬ 0 ≤ x - e := by grind
      by_cases h2 : 0 ≤ y - e
      · have : y = e := by grind
        subst this; simp [h1] <;> grind
      · simp [h1, h2] <;> grind

/-! ### Sums of ramps -/

/-- `Σ_{j<n} w_j · ramp(η - e_j)`: a volume. -/
def rsum (n : Nat) (w e : Nat → Rat) (η : Rat) : Rat :=
  lsum (List.range n) (fun j => w j * ramp (η - e j))

/-- `Σ_{j<n} w_j · step(η - e_j)`: a plan area. -/
def ssum (n : Nat) (w e : Nat → Rat) (η : Rat) : Rat :=
  lsum (List.range n) (fun j => w j * step (η - e j))

theorem rsum_succ (n : Nat) (w e : Nat → Rat) (η : Rat) :
    rsum (n+1) w e η = rsum n w e η + w n * ramp (η - e n) := by
  unfold rsum; rw [List.range_succ, lsum_append]; simp <;> grind

theorem ssum_succ (n : Nat) (w e : Nat → Rat) (η : Rat) :
    ssum (n+1) w e η = ssum n w e η + w n * step (η - e n) := by
  unfold ssum; rw [List.range_succ, lsum_append]; simp <;> grind

theorem rsum_nonneg (n : Nat) (w e : Nat → Rat) (hw : ∀ j, 0 ≤ w j) (η : Rat) :
    0 ≤ rsum n w e η :=
  lsum_nonneg _ _ (fun j _ => mul_nonneg' (hw j) (ramp_nonneg _))

theorem ssum_nonneg (n : Nat) (w e : Nat → Rat) (hw : ∀ j, 0 ≤ w j) (η : Rat) :
    0 ≤ ssum n w e η :=
  lsum_nonneg _ _ (fun j _ => mul_nonneg' (hw j) (step_nonneg _))

/-- With nonnegative weights the plan area is nondecreasing in level. -/
theorem ssum_mono (n : Nat) (w e : Nat → Rat) (hw : ∀ j, 0 ≤ w j)
    {x y : Rat} (h : x ≤ y) : ssum n w e x ≤ ssum n w e y :=
  lsum_le _ _ _ (fun j _ => mul_le_mul_left' (step_mono (by grind)) (hw j))

/-- With nonnegative weights the volume is nondecreasing in level. -/
theorem rsum_mono (n : Nat) (w e : Nat → Rat) (hw : ∀ j, 0 ≤ w j)
    {x y : Rat} (h : x ≤ y) : rsum n w e x ≤ rsum n w e y :=
  lsum_le _ _ _ (fun j _ => mul_le_mul_left' (ramp_mono (by grind)) (hw j))

/-- Convexity: with nonnegative weights, the volume lies above every
tangent line whose slope is the plan area at the point of contact. -/
theorem rsum_tangent (n : Nat) (w e : Nat → Rat) (hw : ∀ j, 0 ≤ w j) (x y : Rat) :
    rsum n w e x + ssum n w e x * (y - x) ≤ rsum n w e y := by
  unfold rsum ssum
  rw [← lsum_mul_right, ← lsum_add]
  apply lsum_le
  intro j _
  have ht := ramp_tangent (x - e j) (y - e j)
  have h2 : (y - e j) - (x - e j) = y - x := by grind
  rw [h2] at ht
  have h3 := mul_le_mul_left' ht (hw j)
  grind

/-- The other side: over `[x, y]` the volume gained is at most the plan
area at the top times the rise (and at least the area at the bottom times
the rise, by `rsum_tangent`). -/
theorem rsum_upper (n : Nat) (w e : Nat → Rat) (hw : ∀ j, 0 ≤ w j) (x y : Rat) :
    rsum n w e y - rsum n w e x ≤ ssum n w e y * (y - x) := by
  have := rsum_tangent n w e hw y x
  grind

/-- If no kink lies strictly between `x` and `y`, the volume gained is the
plan area at `x` times the rise, whatever the signs of the weights. -/
theorem rsum_diff_no_kink (n : Nat) (w e : Nat → Rat) (x y : Rat) (hxy : x ≤ y)
    (he : ∀ j, j < n → e j ≤ x ∨ y ≤ e j) :
    rsum n w e y - rsum n w e x = ssum n w e x * (y - x) := by
  unfold rsum ssum
  rw [← lsum_sub, ← lsum_mul_right]
  apply lsum_congr
  intro j hj
  have hj' : j < n := List.mem_range.mp hj
  have := ramp_diff_no_kink x y (e j) hxy (he j hj')
  have h2 : w j * ramp (y - e j) - w j * ramp (x - e j) =
      w j * (ramp (y - e j) - ramp (x - e j)) := by grind
  rw [h2, this]; grind


/-! ### Lower bound on a sorted table (from hecras1d-lean Stage 2) -/

theorem ramp_of_nonpos {x : Rat} (h : x ≤ 0) : ramp x = 0 := by
  unfold ramp; split <;> grind

theorem step_of_neg {x : Rat} (h : x < 0) : step x = 0 := by
  unfold step; split <;> grind

/-- Lower bound: where the plan area is at least `m`, the volume gained over
`[x, y]` is at least `m · (y - x)`. Breakpoints must be sorted. -/
theorem rsum_lower (w e : Nat → Rat) (m : Rat) : ∀ n : Nat,
    (∀ i j, i ≤ j → j < n → e i ≤ e j) →
    ∀ x y, x ≤ y → (∀ t, x ≤ t → t < y → m ≤ ssum n w e t) →
    m * (y - x) ≤ rsum n w e y - rsum n w e x := by
  intro n
  induction n with
  | zero =>
    intro _ x y hxy ht
    by_cases h : x = y
    · subst h; simp [rsum]; grind
    · have := ht x (by grind) (by grind)
      simp [ssum] at this
      simp [rsum]
      have h2 : 0 ≤ y - x := by grind
      have h3 := mul_le_mul_right' this h2
      grind
  | succ n ih =>
    intro hs x y hxy ht
    have hs' : ∀ i j, i ≤ j → j < n → e i ≤ e j :=
      fun i j hij hj => hs i j hij (by omega)
    -- an interval wholly below the top breakpoint
    have below : ∀ a b, a ≤ b → b ≤ e n →
        (∀ t, a ≤ t → t < b → m ≤ ssum (n+1) w e t) →
        m * (b - a) ≤ rsum (n+1) w e b - rsum (n+1) w e a := by
      intro a b hab hb hta
      have h1 := ih hs' a b hab (fun t h1 h2 => by
        have h3 := hta t h1 h2
        rw [ssum_succ] at h3
        have h4 : step (t - e n) = 0 := step_of_neg (by grind)
        rw [h4] at h3; grind)
      rw [rsum_succ, rsum_succ]
      have r1 : ramp (b - e n) = 0 := ramp_of_nonpos (by grind)
      have r2 : ramp (a - e n) = 0 := ramp_of_nonpos (by grind)
      rw [r1, r2]; grind
    -- an interval wholly above it: no kink inside
    have above : ∀ a b, e n ≤ a → a ≤ b →
        (∀ t, a ≤ t → t < b → m ≤ ssum (n+1) w e t) →
        m * (b - a) ≤ rsum (n+1) w e b - rsum (n+1) w e a := by
      intro a b ha hab hta
      have hd := rsum_diff_no_kink (n+1) w e a b hab (fun j hj => Or.inl (by
        have := hs j n (by omega) (by omega); grind))
      rw [hd]
      by_cases h : a = b
      · subst h; grind
      · have h1 := hta a (by grind) (by grind)
        exact mul_le_mul_right' h1 (by grind)
    by_cases h1 : y ≤ e n
    · exact below x y hxy h1 ht
    · by_cases h2 : e n ≤ x
      · exact above x y h2 hxy ht
      · have hb := below x (e n) (by grind) (by grind)
          (fun t h1 h2 => ht t h1 (by grind))
        have ha := above (e n) y (by grind) (by grind)
          (fun t h1 h2 => ht t (by grind) h2)
        grind


theorem ramp_of_nonneg {x : Rat} (h : 0 ≤ x) : ramp x = x := by
  unfold ramp; simp [h]

theorem step_of_nonneg {x : Rat} (h : 0 ≤ x) : step x = 1 := by
  unfold step; simp [h]

end RasPipe
