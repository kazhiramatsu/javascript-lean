import FlowClassYieldSpreadData
import FlowClassSpreadCollect

/-! Snapshot supported dense arrays in ascending order. The retained
    iterator runs to exhaustion in a local cell list. Commit occurs
    only after the final done observation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)

def scan (o : Objects.Object) : Nat → Nat → Code Data Cells
  | _,0 => .done []
  | i,n+1 =>
    fetch (o.own (Objects.Assign.indexKey i)) fun
      | .data x .. => (scan o (i+1) n).bind fun xs => .done (x::xs)
      | _ => .blocked "non-data array element"

theorem scan_effect (o i n d) :
    effect (scan o i n) d = (snapshot o i n).map fun xs => (xs,d) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scan,snapshot]
    cases o.own (Objects.Assign.indexKey i) with
    | none => rfl
    | some desc =>
      cases desc with
      | accessor _ _ _ _ => rfl
      | data x _ _ _ =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        rw [sequence,ih]
        cases snapshot o (i+1) n <;> rfl

def dense (j : ObjectId) : Code Data Cells :=
  .read fun d =>
  insist (d.arrays.contains j) <|
  fetch (d.heap.node j) fun o =>
    fetch (Objects.Arrays.lengthOf o) fun shape =>
      insist (decide (shape.1 ≤ 64)) (scan o 0 shape.1)

theorem dense_effect (j d) :
    effect (dense j) d = (d.dense j).map fun cells => (cells,d) := by
  rw [dense,effect,Data.dense]
  cases d.arrays.contains j
  · rfl
  cases d.heap.node j with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some,guard,ite_true]
    cases Objects.Arrays.lengthOf o with
    | none => rfl
    | some pair =>
      rcases pair with ⟨n,attr⟩
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      by_cases size : n ≤ 64
      · rw [decide_eq_true size,ite_eq_left size]
        exact scan_effect o 0 n d
      · rw [decide_eq_false size,ite_eq_right size]
        rfl

def commit (i : ObjectId) (vs : Cells) : Code Data Unit :=
  .read fun d => fetch (d.heap.node i) fun _ =>
    fetch (Objects.Arrays.literal none (vs.map some)) fun o =>
      .write {d with heap := d.heap.setNode i o} (.done ())

theorem commit_effect (i vs d) :
    effect (commit i vs) d = (d.commit i vs).map fun t => ((),t) := by
  rw [commit,effect,Data.commit]
  cases d.heap.node i with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases Objects.Arrays.literal none (vs.map some) <;> rfl

def expand (i : ObjectId) (cells : Cells) : Code Data Unit :=
  (isolate cells (Flow.Iteration.spread arrayOps (cells.length + 1))).bind fun
    | ((.exhausted,vs),_) => commit i vs
    | _ => .blocked "array iterator did not finish normally"

theorem expanded (i cells d) :
    effect (expand i cells) d = (d.commit i cells).map fun t => ((),t) := by
  rw [expand,sequence,isolate_eq,Flow.Iteration.spread_effect,exact_array]
  exact commit_effect i cells d

def spreadArray (i : ObjectId) : V → Code Data Unit
  | .object j => .read fun d =>
    insist (d.arrays.contains i && i != j) <|
    (dense j).bind (expand i)
  | _ => .blocked "requires an array"

theorem spread_array (i v d) :
    effect (spreadArray i v) d = (d.spreadArray i v).map (fun t => ((),t)) := by
  cases v with
  | object j =>
    rw [spreadArray,effect,Data.spreadArray]
    cases (d.arrays.contains i && i != j)
    · rfl
    change effect (Flow.Plan.bind _ _) d = _
    rw [sequence,dense_effect]
    cases d.dense j with
    | none => rfl
    | some xs =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,guard,ite_true]
      rw [exact_array]
      exact expanded i xs d
  | _ => rfl

theorem spread_array_iff {i v d t} :
    Flow.Runs machine (spreadArray i v) d () t ↔ ArraySpread d i v t := by
  rw [Flow.Linear.runs_iff,spread_array]
  constructor
  · intro got
    cases ran : d.spreadArray i v with
    | none => rw [ran] at got; cases got
    | some u =>
      rw [ran] at got
      cases got
      exact array_spread ran
  · intro ran
    rw [array_spread_run ran]
    rfl

end JsProof.Test262.YieldSpread.YieldFlow
