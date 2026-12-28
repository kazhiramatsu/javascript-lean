import Test262AsyncIteratorCopyCapture

/-!
The public promise has one await subscriber. Its continuation reads
the array and checks SameValue on every expected element. Only after
that does the async function settle and dispatch asyncTest's own
reaction. Every delivered value is ordinary and non-thenable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)

open AsyncFromSync (Payload Wrapper)

def matchesAt (o : Object) (k : Nat) : List Datum → Bool
  | [] => true
  | x::xs =>
    decide (o.own (indexKey k) = some (.fresh (.primitive x))) && matchesAt o (k+1) xs

theorem match_value {o k xs} (matched : matchesAt o k xs = true) (j : Nat) {v vs}
    (atIndex : xs.drop j = v :: vs) : o.own (indexKey (k+j)) = some (.fresh (.primitive v)) := by
  induction xs generalizing k j with
  | nil => cases j <;> cases atIndex
  | cons x xs ih =>
    rw [matchesAt,Bool.and_eq_true] at matched
    cases j with
    | zero => cases atIndex;exact of_decide_eq_true matched.1
    | succ j =>
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact ih matched.2 j atIndex

def check (s : World) (expected : List Datum) : Bool :=
  let r := s.extra.ready
  match r.heap.node r.target with
  | none => false
  | some o => decide (o.own lengthKey = some (Arrays.lengthDesc expected.length true)) &&
    matchesAt o 0 expected

theorem observed {s : World} {xs} (hit : check s xs = true) :
    ∃ o, s.extra.ready.heap.node s.extra.ready.target = some o ∧
      o.own lengthKey = some (Arrays.lengthDesc xs.length true) ∧
      ∀ j v vs, xs.drop j = v :: vs → o.own (indexKey j) = some (.fresh (.primitive v)) := by
  dsimp only [check] at hit
  split at hit
  · cases hit
  · next o node =>
    rw [Bool.and_eq_true] at hit
    refine ⟨o,node,of_decide_eq_true hit.1,?_⟩
    intro j v vs atIndex
    have got := match_value hit.2 j atIndex
    rw [Nat.zero_add] at got
    exact got

def handle (expected : List Datum) : AsyncFromSync.Client Handler ClientState :=
    fun s src dst action outcome => do
  match action with
  | .next k =>
    guard (dst = 0)
    let .item p done ← s.answer src outcome | none
    if done then finish s k
    else
      let .scalar d := p.value | none
      writeNext s k d
  | .element k =>
    guard (dst = 0)
    let .fulfilled (.scalar d) := outcome | none
    writeNext s k d
  | .compare =>
    guard (src = 0 ∧ dst = 1 ∧ outcome = delivered)
    guard (!s.extra.compared && check s expected)
    let u := {s with extra:={s.extra with compared:=true}}
    u.settle dst success
  | .notify =>
    guard (src = 1 ∧ outcome = success)
    let u := {s with extra:={s.extra with calls:=s.extra.calls ++ [[]]}}
    u.settle dst success

def applyEdits (s : World) (es : List Edit) : Option World := do
  return withHeap s (← edit s.extra.ready.heap es)

def start (r : Ready) : World where
  extra := {ready:=r}
  tasks := ({} : Async.State (AsyncFromSync.Message Handler)).alloc.alloc

def Program.launch (p : Program) : Option World := do
  let first ← pull (start (← p.input.start)) 0
  let second ← applyEdits first p.edits
  let suspended ← listen second 0 1 .compare
  let (_,world) ← suspended.link 1 .notify
  return world

def Program.engine (p : Program) := AsyncFromSync.engine (handle p.expected)

theorem run_to_completion {s t : World} {es}
    (ok : applyEdits s es = some t) :
    t.tasks = s.tasks ∧ t.active = s.active ∧ t.answers = s.answers ∧
      t.extra.ready.heap.extra.active = s.extra.ready.heap.extra.active ∧
      ∀ j, j ≠ source → t.extra.ready.heap.node j = s.extra.ready.heap.node j := by
  obtain ⟨h,changed,ok⟩ := unpack ok
  cases ok
  obtain ⟨slots,frame⟩ := preserves changed
  exact ⟨rfl,rfl,rfl,congrArg State.active slots,frame⟩

theorem first_request {r : Ready} {i fn done value h} {s t : World} {es}
    (path : r.route = .sync i fn)
    (read : nextSync r.heap i fn r.promises = some (done,value,h))
    (requested : pull (start r) 0 = some s) (edited : applyEdits s es = some t) :
    t.tasks.queue = [continuation (withHeap (start r) h) value done] ∧
      t.extra.ready.heap.extra.active = h.extra.active ∧ t.active = some 2 := by
  unfold pull at requested
  dsimp only [start] at requested
  rw [path] at requested
  change (do
    guard (0 < ArraySearch.limit)
    let (d,x,u) ← nextSync r.heap i fn r.promises
    submit (withHeap (start r) u) 0 x d) = some s at requested
  rw [read] at requested
  have send : submit (withHeap (start r) h) 0 value done = some s := requested
  obtain ⟨extra,active,queue,_⟩ := paused send
  obtain ⟨tasks,still,_,same,_⟩ := run_to_completion edited
  rw [tasks,same,extra,still]
  exact ⟨queue,rfl,active⟩
end JsProof.Test262.AsyncIteratorCopy
