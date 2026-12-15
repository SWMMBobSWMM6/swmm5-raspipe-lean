import RasPipeLean
open RasPipe

/-! Runs the Lean models on `cases_lean.txt` (written by run_compare.py) and prints exact results. -/

def parseR (s : String) : Rat :=
  match s.splitOn "/" with
  | [a, b] => ((a.toInt! : Int) : Rat) / ((b.toInt! : Int) : Rat)
  | _ => ((s.toInt! : Int) : Rat)

def showR (x : Rat) : String := toString x.num ++ "/" ++ toString x.den
def showO : Option Nat → String | none => "-1" | some k => toString k

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

def getR (l : List Rat) (k : Nat) : Rat := l.getD k 0

partial def pairsOf : List String → List (String × String)
  | a :: b :: rest => (a, b) :: pairsOf rest
  | _ => []

partial def quadsOf : List String → List (Nat × Nat × Rat × Rat)
  | a :: b :: c :: d :: rest => (a.toNat!, b.toNat!, parseR c, parseR d) :: quadsOf rest
  | _ => []

def tabLine (line : String) : String :=
  match line.splitOn " | " with
  | [a, b] =>
    match words a with
    | _ :: n :: tail :: ev =>
      let ps := pairsOf ev
      let es := ps.map (fun p => parseR p.1)
      let vs := ps.map (fun p => parseR p.2)
      let t : RawTab := ⟨n.toNat!, getR es, getR vs, parseR tail⟩
      let ks := (List.range t.n).map (fun k =>
        showR (t.t1 k) ++ " " ++ showR (t.t2 k) ++ " " ++ showR (t.v1 k) ++ " " ++ showR (t.v2 k))
      let qs := (pairsOf (words b)).map (fun p =>
        let x := parseR p.1
        let h := p.2.toNat!
        showO (t.tabFind x h) ++ " " ++ showR (t.cellV x h))
      " ".intercalate ks ++ " | " ++ " ".intercalate qs
    | _ => "bad"
  | _ => "bad"

def stepLine (line : String) : String :=
  match words line with
  | [_, C, r, rem, dtMin, cf, quiet] =>
    showR (pickStep (parseR C) (parseR dtMin) (cf == "1") (quiet == "1") (parseR rem) (parseR r))
  | _ => "bad"

def matLine (line : String) : String :=
  match line.splitOn " | " with
  | [a, b, c] =>
    match words a with
    | _ :: _ :: order =>
      let dg := (words b).map parseR
      let ks := quadsOf (words c)
      let M : Nat → Nat → Rat := fun i j =>
        if i = j then getR dg i
        else match ks.find? (fun q => q.1 = i ∧ q.2.1 = j) with
          | some q => q.2.2.1
          | none => match ks.find? (fun q => q.1 = j ∧ q.2.1 = i) with
            | some q => q.2.2.2
            | none => 0
      " ".intercalate ((pivots (order.map String.toNat!) M).map showR)
    | _ => "bad"
  | _ => "bad"

def main (args : List String) : IO Unit := do
  let ls ← IO.FS.lines (args.headD "cases_lean.txt")
  let tabs := ls.toList.filter (·.startsWith "TAB")
  let steps := ls.toList.filter (·.startsWith "STEP")
  let mats := ls.toList.filter (·.startsWith "MAT")
  IO.println ("\n".intercalate (tabs.map tabLine ++ ["STEPS"] ++ steps.map stepLine ++
    ["MATS"] ++ mats.map matLine))
