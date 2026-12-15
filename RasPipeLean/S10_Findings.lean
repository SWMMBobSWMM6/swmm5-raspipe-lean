import RasPipeLean.S9_Backtrack

/-!
# Stage 10. Finding F2: a manhole cell that can pond loses its pressure storage above its last table point

`buildNodeTable`, `raspipe.c` lines 1362 to 1371, adds the
`RASPIPE_PRESSURE_AREA` storage to the volume at each break point above the
highest pipe crown, then hands `tabSplit` the slope above the last point:

```c
v = shaftV(i, e[m]) + piecesV(i, e[m]);
if (RasPipePressArea > 0.0 && e[m] > crown)
    v += RasPipePressArea * bar * (e[m] - crown);
if (!c->canPond && e[m] > top) v += TFLOOD * (e[m] - top);
t->v[m] = v;
...
tabSplit(t, c->canPond ? Node[i].pondedArea : TFLOOD);
```

Below the last point the table holds the storage `P · bar` per foot of head.
Above it the slope is the ponded area alone, so the storage stops counting.
For a pipe cell (line 1395) the tail is `RasPipePressArea * p->barrels`, so the
two kinds of cell disagree. `tail_storage_gap` proves that two tables with the
same points, one with tail `A` and one with tail `A + δ`, differ above the last
point by exactly `δ (x - e[n-1])`: with `A` the ponded area and `δ = P · bar`,
that is the water the manhole cell fails to store once the level rises above its
last table point (its rim, for a manhole that can pond). With `TFLOOD = 1e7 ft²`
as the tail of a manhole that cannot pond, the same gap is a relative `1e-6`
and does not matter.
-/

namespace RasPipe
namespace RawTab

/-- The same table with a different tail slope. -/
def withTail (t : RawTab) (τ : Rat) : RawTab := ⟨t.n, t.e, t.v, τ⟩

theorem withTail_vfix (t : RawTab) (τ : Rat) (k : Nat) : (t.withTail τ).vfix k = t.vfix k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [vfix]; rw [ih]; rfl

theorem withTail_slope (t : RawTab) (τ : Rat) {k : Nat} (hk : k + 1 < t.n) :
    (t.withTail τ).slope k = t.slope k := by
  unfold slope
  show (if k + 1 < t.n then ((t.withTail τ).vfix (k+1) - (t.withTail τ).vfix k) /
    (t.e (k+1) - t.e k) else τ) = _
  rw [ite_pos' hk, ite_pos' hk, withTail_vfix, withTail_vfix]

theorem withTail_bsearch (t : RawTab) (τ x : Rat) : ∀ f lo hi,
    (t.withTail τ).bsearch x f lo hi = t.bsearch x f lo hi := by
  intro f
  induction f with
  | zero => intro lo hi; rfl
  | succ f ih => intro lo hi; simp only [bsearch]; rw [ih, ih]; rfl

theorem withTail_tabFind (t : RawTab) (τ x : Rat) (k : Nat) :
    (t.withTail τ).tabFind x k = t.tabFind x k := by
  unfold tabFind; rw [withTail_bsearch]; rfl

theorem last_valid (t : RawTab) (h : t.Good) {x : Rat} (hx : t.e (t.n - 1) ≤ x) :
    t.Valid (t.n - 1) x := ⟨by have := h.npos; omega, hx, Or.inl (by have := h.npos; omega)⟩

/-- Above the last point, `cellV` is the last volume plus the tail times the
rise. -/
theorem cellV_above_last (t : RawTab) (h : t.Good) {x : Rat} (hx : t.e (t.n - 1) ≤ x)
    (hint : Nat) : t.cellV x hint = t.vfix (t.n - 1) + t.tail * (x - t.e (t.n - 1)) := by
  have hn := h.npos
  have hx0 : t.e 0 ≤ x := by
    rcases Nat.eq_zero_or_pos (t.n - 1) with h0 | h0
    · rw [h0] at hx; exact hx
    · have := h.inc 0 (t.n - 1) h0 (by omega); grind
  obtain ⟨j, hj, vj⟩ := (t.tabFind_valid h x hint).2 hx0
  have : j = t.n - 1 := t.valid_unique h vj (t.last_valid h hx)
  subst this
  unfold cellV; rw [hj]; simp only
  rw [t.cellVAt_eq h (by omega)]
  unfold slope; rw [ite_neg' (by omega)]

/-- **Finding F2.** Changing only the tail slope by `δ` changes the volume
above the last point by `δ (x - e[n-1])`, and nothing below it. -/
theorem tail_storage_gap (t : RawTab) (h : t.Good) (A δ : Rat) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    {x : Rat} (hx : t.e (t.n - 1) ≤ x) (hint : Nat) :
    (t.withTail (A + δ)).cellV x hint - (t.withTail A).cellV x hint = δ * (x - t.e (t.n - 1)) := by
  have g1 : (t.withTail (A + δ)).Good := ⟨h.npos, h.inc, by show 0 ≤ A + δ; grind⟩
  have g2 : (t.withTail A).Good := ⟨h.npos, h.inc, hA⟩
  rw [cellV_above_last _ g1 hx, cellV_above_last _ g2 hx, withTail_vfix, withTail_vfix]
  show t.vfix (t.n - 1) + (A + δ) * (x - t.e (t.n - 1)) -
    (t.vfix (t.n - 1) + A * (x - t.e (t.n - 1))) = _
  grind

/-- Below the last point the two tables agree: the gap is only above it. -/
theorem tail_no_gap_below (t : RawTab) (h : t.Good) (A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {x : Rat} (hx : x < t.e (t.n - 1)) (hint : Nat) :
    (t.withTail A).cellV x hint = (t.withTail B).cellV x hint := by
  have g1 : (t.withTail A).Good := ⟨h.npos, h.inc, hA⟩
  have g2 : (t.withTail B).Good := ⟨h.npos, h.inc, hB⟩
  have hfA := withTail_tabFind t A x hint
  have hfB := withTail_tabFind t B x hint
  unfold cellV
  rw [hfA, hfB]
  by_cases c : x < t.e 0
  · rw [(t.tabFind_valid h x hint).1 c]
  · obtain ⟨j, hj, vj⟩ := (t.tabFind_valid h x hint).2 (by grind)
    rw [hj]; simp only
    obtain ⟨a1, a2, a3⟩ := vj
    have hk : j + 1 < t.n := by
      rcases a3 with c3 | c3
      · exfalso
        have : j = t.n - 1 := by omega
        rw [this] at a2; grind
      · rcases Nat.lt_or_ge (j + 1) t.n with h1 | h1
        · exact h1
        · exfalso
          have : j = t.n - 1 := by omega
          rw [this] at a2; grind
    rw [(t.withTail A).cellVAt_eq g1 (k := j) a1 x, (t.withTail B).cellVAt_eq g2 (k := j) a1 x,
        withTail_vfix, withTail_vfix, withTail_slope t A hk, withTail_slope t B hk]
    rfl

end RawTab
end RasPipe
