import RasPipeLean.S1_TabSplit

/-!
# Stage 2. `tabFind` always finds the right interval; the volume never falls

`raspipe.c` lines 347 to 362:

```c
static int tabFind(TTab *t, double x, int *hint)
{
    int k = *hint, lo, hi, m, n = t->n;
    if (x < t->e[0]) return -1;
    if (k >= 0 && k < n && x >= t->e[k] && (k == n - 1 || x < t->e[k+1])) return k;
    if (k >= 0 && k + 1 < n && x >= t->e[k+1] && (k + 1 == n - 1 || x < t->e[k+2]))
        return *hint = k + 1;
    if (k > 0 && k < n && x < t->e[k] && x >= t->e[k-1]) return *hint = k - 1;
    lo = 0; hi = n - 1;
    while (lo < hi)
    {
        m = (lo + hi + 1) / 2;
        if (x >= t->e[m]) lo = m; else hi = m - 1;
    }
    return *hint = lo;
}
```

For a table with strictly increasing points and any hint, the result is `-1`
exactly when `x` is below the first point, and otherwise the one interval that
holds `x` (`tabFind_valid`, `valid_unique`). With that, `cellV` (line 364) is the
ramp sum of Stage 1 at every level, so it never falls (`cellV_mono`), and the
rising and falling parts the nested Newton uses are convex with slopes `t1`,
`t2` (`codeV1_tangent`, `codeV2_tangent`). The hint can only make the search
faster: every hint gives the same answer (`tabFind_hint_irrelevant`).
-/

namespace RasPipe
namespace RawTab

/-- The `while (lo < hi)` loop, with fuel. -/
def bsearch (t : RawTab) (x : Rat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    if lo < hi then
      if t.e ((lo + hi + 1) / 2) ≤ x then bsearch t x f ((lo + hi + 1) / 2) hi
      else bsearch t x f lo ((lo + hi + 1) / 2 - 1)
    else lo

/-- `tabFind`, line by line. `none` is the code's `-1`. -/
def tabFind (t : RawTab) (x : Rat) (k : Nat) : Option Nat :=
  if x < t.e 0 then none
  else if k < t.n ∧ t.e k ≤ x ∧ (k = t.n - 1 ∨ x < t.e (k+1)) then some k
  else if k + 1 < t.n ∧ t.e (k+1) ≤ x ∧ (k + 1 = t.n - 1 ∨ x < t.e (k+2)) then some (k+1)
  else if 0 < k ∧ k < t.n ∧ x < t.e k ∧ t.e (k-1) ≤ x then some (k-1)
  else some (bsearch t x t.n 0 (t.n - 1))

/-- The search invariant. -/
def Inv (t : RawTab) (x : Rat) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi < t.n ∧ t.e lo ≤ x ∧ (hi + 1 = t.n ∨ x < t.e (hi+1))

theorem bsearch_valid (t : RawTab) (x : Rat) : ∀ f lo hi, hi - lo < f →
    t.Inv x lo hi → t.Valid (t.bsearch x f lo hi) x := by
  intro f
  induction f with
  | zero => intro lo hi h; omega
  | succ f ih =>
    intro lo hi hf hinv
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    simp only [bsearch]
    by_cases hlt : lo < hi
    · rw [ite_pos' hlt]
      have hm1 : lo < (lo + hi + 1) / 2 := by omega
      have hm2 : (lo + hi + 1) / 2 ≤ hi := by omega
      by_cases hx : t.e ((lo + hi + 1) / 2) ≤ x
      · rw [ite_pos' hx]
        exact ih _ _ (by omega) ⟨hm2, h2, hx, h4⟩
      · rw [ite_neg' hx]
        have : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
        refine ih _ _ (by omega) ⟨by omega, by omega, h3, Or.inr ?_⟩
        rw [this]; grind
    · rw [ite_neg' hlt]
      have : lo = hi := by omega
      subst this
      exact ⟨h2, h3, h4⟩

/-- A level at or above the first point lies on some interval. -/
theorem exists_valid (t : RawTab) (h : t.Good) {x : Rat} (hx : t.e 0 ≤ x) :
    t.Valid (t.bsearch x t.n 0 (t.n - 1)) x :=
  t.bsearch_valid x t.n 0 (t.n - 1) (by have := h.npos; omega)
    ⟨by omega, by have := h.npos; omega, hx, Or.inl (by have := h.npos; omega)⟩

/-- On a strictly increasing table only one interval holds a level. -/
theorem valid_unique (t : RawTab) (h : t.Good) {x : Rat} {i j : Nat}
    (hi : t.Valid i x) (hj : t.Valid j x) : i = j := by
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨hj1, hj2, hj3⟩ := hj
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · rcases hi3 with h2 | h2
    · omega
    · have : t.e (i+1) ≤ t.e j := by
        rcases Nat.lt_or_ge (i+1) j with h3 | h3
        · exact Rat.le_of_lt (h.inc _ _ h3 hj1)
        · have : j = i + 1 := by omega
          subst this; exact Rat.le_refl
      grind
  · exact h1
  · rcases hj3 with h2 | h2
    · omega
    · have : t.e (j+1) ≤ t.e i := by
        rcases Nat.lt_or_ge (j+1) i with h3 | h3
        · exact Rat.le_of_lt (h.inc _ _ h3 hi1)
        · have : i = j + 1 := by omega
          subst this; exact Rat.le_refl
      grind

/-- **`tabFind` is correct.** Below the first point it returns `-1`; at or
above it, it returns the interval holding `x`, whatever the hint. -/
theorem tabFind_valid (t : RawTab) (h : t.Good) (x : Rat) (k : Nat) :
    (x < t.e 0 → t.tabFind x k = none) ∧
    (t.e 0 ≤ x → ∃ j, t.tabFind x k = some j ∧ t.Valid j x) := by
  constructor
  · intro hx; simp [tabFind, hx]
  · intro hx
    have hn := h.npos
    have hx' : ¬ x < t.e 0 := by grind
    unfold tabFind
    rw [ite_neg' hx']
    by_cases c1 : k < t.n ∧ t.e k ≤ x ∧ (k = t.n - 1 ∨ x < t.e (k+1))
    · rw [ite_pos' c1]
      obtain ⟨a, b, c⟩ := c1
      exact ⟨k, rfl, a, b, Or.elim c (fun c => Or.inl (by omega)) (fun c => Or.inr c)⟩
    · rw [ite_neg' c1]
      by_cases c2 : k + 1 < t.n ∧ t.e (k+1) ≤ x ∧ (k + 1 = t.n - 1 ∨ x < t.e (k+2))
      · rw [ite_pos' c2]
        obtain ⟨a, b, c⟩ := c2
        exact ⟨k+1, rfl, a, b, Or.elim c (fun c => Or.inl (by omega)) (fun c => Or.inr c)⟩
      · rw [ite_neg' c2]
        by_cases c3 : 0 < k ∧ k < t.n ∧ x < t.e k ∧ t.e (k-1) ≤ x
        · rw [ite_pos' c3]
          obtain ⟨a, b, c, d⟩ := c3
          have : k - 1 + 1 = k := by omega
          exact ⟨k-1, rfl, by omega, d, Or.inr (by rw [this]; exact c)⟩
        · rw [ite_neg' c3]
          exact ⟨_, rfl, t.exists_valid h hx⟩

/-- The hint never changes the answer. -/
theorem tabFind_hint_irrelevant (t : RawTab) (h : t.Good) (x : Rat) (k k' : Nat) :
    t.tabFind x k = t.tabFind x k' := by
  by_cases hx : x < t.e 0
  · rw [(t.tabFind_valid h x k).1 hx, (t.tabFind_valid h x k').1 hx]
  · have hx' : t.e 0 ≤ x := by grind
    obtain ⟨j, hj, vj⟩ := (t.tabFind_valid h x k).2 hx'
    obtain ⟨j', hj', vj'⟩ := (t.tabFind_valid h x k').2 hx'
    rw [hj, hj', t.valid_unique h vj vj']

/-! ### `cellV` and the two parts the nested Newton reads -/

/-- Line 364, `cellV`: 0 below the table, else line 371 on the interval found. -/
def cellV (t : RawTab) (x : Rat) (hint : Nat) : Rat :=
  match t.tabFind x hint with
  | none => 0
  | some k => t.cellVAt k x

/-- Line 798: the rising part `v1[k] + t1[k](x - e[k])`, 0 below the table (line 795). -/
def codeV1 (t : RawTab) (x : Rat) (hint : Nat) : Rat :=
  match t.tabFind x hint with
  | none => 0
  | some k => t.v1 k + t.t1 k * (x - t.e k)

/-- Line 776: the falling part `v2[k] + t2[k](x - e[k])`, 0 below the table (line 773). -/
def codeV2 (t : RawTab) (x : Rat) (hint : Nat) : Rat :=
  match t.tabFind x hint with
  | none => 0
  | some k => t.v2 k + t.t2 k * (x - t.e k)

/-- The slopes the code pairs with them: `t1[k]` (line 799), `t2[k]` (line 777). -/
def codeT1 (t : RawTab) (x : Rat) (hint : Nat) : Rat :=
  match t.tabFind x hint with
  | none => 0
  | some k => t.t1 k

def codeT2 (t : RawTab) (x : Rat) (hint : Nat) : Rat :=
  match t.tabFind x hint with
  | none => 0
  | some k => t.t2 k

theorem rsum_below (n : Nat) (w e : Nat → Rat) (x : Rat)
    (hb : ∀ j, j < n → x < e j) : rsum n w e x = 0 := by
  unfold rsum
  rw [lsum_congr _ _ (fun _ => 0)]
  · exact lsum_zero _
  · intro j hj; rw [ramp_of_nonpos (by have := hb j (List.mem_range.mp hj); grind)]; grind

theorem ssum_below (n : Nat) (w e : Nat → Rat) (x : Rat)
    (hb : ∀ j, j < n → x < e j) : ssum n w e x = 0 := by
  unfold ssum
  rw [lsum_congr _ _ (fun _ => 0)]
  · exact lsum_zero _
  · intro j hj; rw [step_of_neg (by have := hb j (List.mem_range.mp hj); grind)]; grind

theorem below_all (t : RawTab) (h : t.Good) {x : Rat} (hx : x < t.e 0) :
    ∀ j, j < t.n → x < t.e j := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; exact hx
  · have := h.inc 0 j h0 hj; grind

/-- A table whose first volume is 0, as both of the code's tables are
(line 1392 for pipes; for manholes the lowest point is below every piece). -/
def Based (t : RawTab) : Prop := t.v 0 = 0

/-- **The code's volume is the ramp sum at every level.** -/
theorem cellV_eq (t : RawTab) (h : t.Good) (hb : t.Based) (x : Rat) (hint : Nat) :
    t.cellV x hint = rsum t.n t.dlt t.e x := by
  unfold cellV
  by_cases hx : x < t.e 0
  · rw [(t.tabFind_valid h x hint).1 hx]
    exact (rsum_below _ _ _ _ (t.below_all h hx)).symm
  · obtain ⟨j, hj, vj⟩ := (t.tabFind_valid h x hint).2 (by grind)
    rw [hj]; simp only
    rw [t.code_vol_eq_ramps h vj]
    show t.vfix 0 + _ = _
    simp only [vfix]; rw [hb]; grind

theorem codeV1_eq (t : RawTab) (h : t.Good) (hb : t.Based) (x : Rat) (hint : Nat) :
    t.codeV1 x hint = rsum t.n t.up t.e x ∧ t.codeT1 x hint = ssum t.n t.up t.e x := by
  unfold codeV1 codeT1
  by_cases hx : x < t.e 0
  · rw [(t.tabFind_valid h x hint).1 hx]
    exact ⟨(rsum_below _ _ _ _ (t.below_all h hx)).symm,
           (ssum_below _ _ _ _ (t.below_all h hx)).symm⟩
  · obtain ⟨j, hj, vj⟩ := (t.tabFind_valid h x hint).2 (by grind)
    rw [hj]; simp only
    refine ⟨?_, (t.code_area_eq_steps h vj).2.1⟩
    rw [t.code_v1_eq_ramps h vj]
    show t.vfix 0 + _ = _
    simp only [vfix]; rw [hb]; grind

theorem codeV2_eq (t : RawTab) (h : t.Good) (x : Rat) (hint : Nat) :
    t.codeV2 x hint = rsum t.n t.dn t.e x ∧ t.codeT2 x hint = ssum t.n t.dn t.e x := by
  unfold codeV2 codeT2
  by_cases hx : x < t.e 0
  · rw [(t.tabFind_valid h x hint).1 hx]
    exact ⟨(rsum_below _ _ _ _ (t.below_all h hx)).symm,
           (ssum_below _ _ _ _ (t.below_all h hx)).symm⟩
  · obtain ⟨j, hj, vj⟩ := (t.tabFind_valid h x hint).2 (by grind)
    rw [hj]; simp only
    exact ⟨t.code_v2_eq_ramps h vj, (t.code_area_eq_steps h vj).2.2⟩

theorem up_nonneg (t : RawTab) (j : Nat) : 0 ≤ t.up j := pos_nonneg _
theorem dn_nonneg (t : RawTab) (j : Nat) : 0 ≤ t.dn j := neg_nonneg _

/-- **V1 is convex with slope t1**: the tangent the nested Newton relies on. -/
theorem codeV1_tangent (t : RawTab) (h : t.Good) (hb : t.Based) (x y : Rat) (i j : Nat) :
    t.codeV1 x i + t.codeT1 x i * (y - x) ≤ t.codeV1 y j := by
  obtain ⟨a, b⟩ := t.codeV1_eq h hb x i
  obtain ⟨c, _⟩ := t.codeV1_eq h hb y j
  rw [a, b, c]; exact rsum_tangent _ _ _ t.up_nonneg x y

/-- **V2 is convex with slope t2**: freezing it as a tangent (lines 776-777)
never overstates it. -/
theorem codeV2_tangent (t : RawTab) (h : t.Good) (x y : Rat) (i j : Nat) :
    t.codeV2 x i + t.codeT2 x i * (y - x) ≤ t.codeV2 y j := by
  obtain ⟨a, b⟩ := t.codeV2_eq h x i
  obtain ⟨c, _⟩ := t.codeV2_eq h y j
  rw [a, b, c]; exact rsum_tangent _ _ _ t.dn_nonneg x y

/-- `V = V1 - V2` at every level, as `cellV` computes it. -/
theorem cellV_split (t : RawTab) (h : t.Good) (hb : t.Based) (x : Rat) (hint : Nat) :
    t.cellV x hint = t.codeV1 x hint - t.codeV2 x hint := by
  rw [t.cellV_eq h hb, (t.codeV1_eq h hb x hint).1, (t.codeV2_eq h x hint).1]
  unfold rsum; rw [← lsum_sub]; apply lsum_congr; intro j _
  rw [dlt_split]; grind

/-- The plan area the code reads never goes negative. -/
theorem area_nonneg (t : RawTab) (h : t.Good) (z : Rat) : 0 ≤ ssum t.n t.dlt t.e z := by
  by_cases hz : z < t.e 0
  · rw [ssum_below _ _ _ _ (t.below_all h hz)]; exact Rat.le_refl
  · have v := t.exists_valid h (x := z) (by grind)
    rw [ssum_on_interval t.e t.dlt t.n _ z h.inc v.1 v.2.1 v.2.2]
    have := t.slope_nonneg h (t.bsearch z t.n 0 (t.n - 1))
    have e := t.t1_sub_t2 (t.bsearch z t.n 0 (t.n - 1))
    rw [t.t1_eq_psum, t.t2_eq_psum] at e
    rw [psum_sub _ _ _ t.dlt_split]; grind

/-- **The volume never falls** as the level rises, for any hints. -/
theorem cellV_mono (t : RawTab) (h : t.Good) (hb : t.Based) {x y : Rat} (hxy : x ≤ y)
    (i j : Nat) : t.cellV x i ≤ t.cellV y j := by
  rw [t.cellV_eq h hb, t.cellV_eq h hb]
  have := rsum_lower t.dlt t.e 0 t.n
    (fun a b hab hb' => by
      rcases Nat.lt_or_ge a b with c | c
      · exact Rat.le_of_lt (h.inc a b c hb')
      · have : a = b := by omega
        subst this; exact Rat.le_refl)
    x y hxy (fun z _ _ => t.area_nonneg h z)
  grind

end RawTab
end RasPipe
