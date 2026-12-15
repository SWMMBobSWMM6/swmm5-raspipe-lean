import RasPipeLean.S8_SubSteps

/-!
# Stage 9. `backtrack`: the advected velocity never exceeds the old ones

`raspipe.c` lines 1844 to 1913, the explicit Eulerian-Lagrangian step of the
full equations. From face `k` it walks upstream one face at a time:

```c
if (c->Am <= 0.0) return c->uOld;
...
if (s * vs <= 0.0) return c->uOld;
dist = s * vs * tau;
if (dist <= dx) return c->uOld + dist / dx * (vUp - c->uOld);
if (g == NULL) return 0.0;
tau -= dx / (s * vs);
k = n;
```

At the end of the conduit the upstream value `vUp` is the velocity across a
two-conduit junction (lines 1879 to 1894) or 0, water at rest. The comment says
"the interpolation stays at Courant <= 1 however long the step is, and a value
interpolated between its neighbors can't blow up".

The walk is modelled over the list of faces it visits, each with its old
velocity, the advective speed `s · vs` the code computes there, and whether it
is wet. The list is finite (one face per pass, at most `nf`), which is why the
loop ends. Proved (`walk_bounds`): if every old velocity on the path, the
junction velocity and 0 lie in `[lo, hi]`, so does the result. With
`lo = -U`, `hi = U`: the advected velocity is never larger in size than the
largest old velocity it passes (`walk_abs_le`).
-/

namespace RasPipe

/-- A face on the walk: old velocity, advective speed toward it (`s · vs`),
and whether it is wet (`Am > 0`). -/
structure BFace where
  u : Rat
  sv : Rat
  wet : Bool

/-- The end of the conduit (lines 1873 to 1909): upstream value from the
junction if it carries water the same way, else 0. -/
def endCase (cu : Rat) (useThru : Bool) (uThru svEnd dxEnd tau : Rat) : Rat :=
  let vUp := if useThru then uThru else 0
  if svEnd ≤ 0 then cu
  else if svEnd * tau ≤ dxEnd then cu + svEnd * tau / dxEnd * (vUp - cu)
  else vUp

/-- The walk over the faces visited, nearest first. -/
def walk (dx : Rat) (useThru : Bool) (uThru svEnd dxEnd : Rat) : List BFace → Rat → Rat
  | [], _ => 0
  | [c], tau => endCase c.u useThru uThru svEnd dxEnd tau
  | c :: g :: rest, tau =>
    if c.wet = false then c.u
    else if c.sv ≤ 0 then c.u
    else if c.sv * tau ≤ dx then c.u + c.sv * tau / dx * (g.u - c.u)
    else walk dx useThru uThru svEnd dxEnd (g :: rest) (tau - dx / c.sv)

/-- Interpolating between two values never leaves the range they share. -/
theorem interp_bounds {lo hi a b θ : Rat} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : lo ≤ a + θ * (b - a) ∧ a + θ * (b - a) ≤ hi := by
  rcases (show a ≤ b ∨ b < a by grind) with h | h
  · have k1 := mul_le_mul_left' (show 0 ≤ b - a by grind) h0
    have k2 := mul_le_mul_right' h1 (show 0 ≤ b - a by grind)
    constructor <;> grind
  · have k1 := mul_le_mul_left' (show 0 ≤ a - b by grind) h0
    have k2 := mul_le_mul_right' h1 (show 0 ≤ a - b by grind)
    constructor <;> grind

theorem frac_bounds {sv tau dx : Rat} (hsv : 0 < sv) (ht : 0 < tau) (hdx : 0 < dx)
    (h : sv * tau ≤ dx) : 0 ≤ sv * tau / dx ∧ sv * tau / dx ≤ 1 := by
  constructor
  · exact div_nonneg' (Rat.le_of_lt (mul_pos' hsv ht)) hdx
  · apply div_le_of_le_mul' hdx; grind

theorem endCase_bounds {lo hi cu uThru svEnd dxEnd tau : Rat} (useThru : Bool)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hc : lo ≤ cu ∧ cu ≤ hi) (hu : lo ≤ uThru ∧ uThru ≤ hi)
    (hdx : 0 < dxEnd) (ht : 0 < tau) :
    lo ≤ endCase cu useThru uThru svEnd dxEnd tau ∧ endCase cu useThru uThru svEnd dxEnd tau ≤ hi := by
  have hv : lo ≤ (if useThru then uThru else 0) ∧ (if useThru then uThru else 0) ≤ hi := by
    split <;> grind
  unfold endCase; simp only
  by_cases h1 : svEnd ≤ 0
  · rw [ite_pos' h1]; exact hc
  · rw [ite_neg' h1]
    by_cases h2 : svEnd * tau ≤ dxEnd
    · rw [ite_pos' h2]
      obtain ⟨f0, f1⟩ := frac_bounds (show 0 < svEnd by grind) ht hdx h2
      exact interp_bounds hc hv f0 f1
    · rw [ite_neg' h2]; exact hv

/-- **The advected velocity stays within the range of the old velocities it
passes** (and the junction velocity, and 0). -/
theorem walk_bounds (dx : Rat) (useThru : Bool) (uThru svEnd dxEnd lo hi : Rat)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hu : lo ≤ uThru ∧ uThru ≤ hi)
    (hdx : 0 < dx) (hdxE : 0 < dxEnd) :
    ∀ (path : List BFace) (tau : Rat), 0 < tau → (∀ c ∈ path, lo ≤ c.u ∧ c.u ≤ hi) →
    lo ≤ walk dx useThru uThru svEnd dxEnd path tau ∧
      walk dx useThru uThru svEnd dxEnd path tau ≤ hi := by
  intro path
  induction path with
  | nil => intro _ _ _; simp [walk]; grind
  | cons c rest ih =>
    intro tau ht hp
    have hc := hp c (by simp)
    cases rest with
    | nil => simp only [walk]; exact endCase_bounds useThru hlo hhi hc hu hdxE ht
    | cons g rest' =>
      have hg := hp g (by simp)
      simp only [walk]
      by_cases w : c.wet = false
      · rw [ite_pos' w]; exact hc
      · rw [ite_neg' w]
        by_cases s0 : c.sv ≤ 0
        · rw [ite_pos' s0]; exact hc
        · rw [ite_neg' s0]
          have hsv : 0 < c.sv := by grind
          by_cases d : c.sv * tau ≤ dx
          · rw [ite_pos' d]
            obtain ⟨f0, f1⟩ := frac_bounds hsv ht hdx d
            exact interp_bounds hc hg f0 f1
          · rw [ite_neg' d]
            -- the time left after crossing one face interval is still positive
            have ht' : 0 < tau - dx / c.sv := by
              have : dx / c.sv < tau := by
                rcases (show dx / c.sv < tau ∨ tau ≤ dx / c.sv by grind) with h | h
                · exact h
                · have := mul_le_mul_left' h (Rat.le_of_lt hsv)
                  have e : c.sv * (dx / c.sv) = dx := mul_div_cancel'' (by grind)
                  grind
              grind
            exact ih _ ht' (fun x hx => hp x (by simp [hx]))

/-- With a bound `U` on every old velocity passed and on the junction
velocity: the advected velocity is no larger than `U` in size. -/
theorem walk_abs_le (dx : Rat) (useThru : Bool) (uThru svEnd dxEnd U : Rat)
    (hU : -U ≤ uThru ∧ uThru ≤ U) (hdx : 0 < dx) (hdxE : 0 < dxEnd)
    (path : List BFace) (tau : Rat) (ht : 0 < tau) (hp : ∀ c ∈ path, -U ≤ c.u ∧ c.u ≤ U) :
    -U ≤ walk dx useThru uThru svEnd dxEnd path tau ∧ walk dx useThru uThru svEnd dxEnd path tau ≤ U := by
  have h0 : 0 ≤ U := by grind
  exact walk_bounds dx useThru uThru svEnd dxEnd (-U) U (by grind) h0 hU hdx hdxE path tau ht hp

end RasPipe
