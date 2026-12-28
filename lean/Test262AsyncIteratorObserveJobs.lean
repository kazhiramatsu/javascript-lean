import Test262AsyncIteratorObservePull

/-!
Observable order comes from a second dense array. Its properties
are checked after the result and before the enclosing async function
settles. Both arrays retain their exact final lengths.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

open AsyncIteratorCopy (Handler delivered success matchesAt match_value)

def checkArray (h : Memory) (i : Nat) (xs : List Datum) : Bool :=
  match h.node i with
  | none => false
  | some o =>
    decide (o.own lengthKey = some (Arrays.lengthDesc xs.length true)) && matchesAt o 0 xs

def ArrayContents (h : Memory) (i : Nat) (xs : List Datum) : Prop :=
  ∃ o, h.node i = some o ∧ o.own lengthKey = some (Arrays.lengthDesc xs.length true) ∧
    ∀ j v vs, xs.drop j = v :: vs → o.own (indexKey j) = some (.fresh (.primitive v))

theorem confirmed {h i xs} (hit : checkArray h i xs = true) : ArrayContents h i xs := by
  dsimp only [checkArray] at hit
  split at hit
  · cases hit
  · next o node =>
    rw [Bool.and_eq_true] at hit
    refine ⟨o,node,of_decide_eq_true hit.1,?_⟩
    intro j v vs atIndex
    have got := match_value hit.2 j atIndex
    rw [Nat.zero_add] at got
    exact got

def check (s : World) (p : Program) : Bool :=
  let r := s.extra.ready
  checkArray r.heap r.target p.expected && checkArray r.heap logId (p.events.map Datum.text)

theorem arrays {s p} (ok : check s p = true) :
    ArrayContents s.extra.ready.heap s.extra.ready.target p.expected ∧
    ArrayContents s.extra.ready.heap logId (p.events.map Datum.text) := by
  obtain ⟨result,events⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨confirmed result,confirmed events⟩

def handle (p : Program) : AsyncFromSync.Client Handler ClientState :=
    fun s src dst action outcome => do
  match action with
  | .next k =>
    guard (dst = 0)
    let .item x done ← s.answer src outcome | none
    if done then finish s k
    else
      let .scalar d := x.value | none
      write p.input s k d
  | .element k =>
    guard (dst = 0)
    let .fulfilled (.scalar d) := outcome | none
    write p.input s k d
  | .compare =>
    guard (src = 0 ∧ dst = 1 ∧ outcome = delivered)
    guard (!s.extra.compared && check s p)
    let u := {s with extra:={s.extra with compared:=true}}
    u.settle dst success
  | .notify =>
    guard (src = 1 ∧ outcome = success)
    let u := {s with extra:={s.extra with calls:=s.extra.calls ++ [[]]}}
    u.settle dst success

def start (r : Ready) : World where
  extra := {ready:=r}
  tasks := ({} : Async.State (AsyncFromSync.Message Handler)).alloc.alloc

def Program.launch (p : Program) : Option World := do
  let first ← pull p.input (start (← p.input.prepare)) 0
  let suspended ← listen first 0 1 .compare
  let (_,world) ← suspended.link 1 .notify
  return world

def Program.engine (p : Program) := AsyncFromSync.engine (handle p)

theorem initialized {p : Program} {s} (ok : p.launch = some s) :
    ∃ r t u id, p.input.prepare = some r ∧ pull p.input (start r) 0 = some t ∧
      listen t 0 1 .compare = some u ∧ u.link 1 .notify = some (id,s) := by
  obtain ⟨r,setup,ok⟩ := unpack ok
  obtain ⟨t,pulled,ok⟩ := unpack ok
  obtain ⟨u,wait,ok⟩ := unpack ok
  obtain ⟨⟨id,w⟩,notify,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,_,_,setup,pulled,wait,notify⟩
end JsProof.Test262.AsyncIteratorObserve
