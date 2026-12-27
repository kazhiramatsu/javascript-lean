import Test262ModuleJSONJobs

/-!
Two imports of the same JavaScript module. Each has a distinct capability, then Promise.all allocates its result and two ignored then results. Handle both possible host orders, including publication between the two element jobs. A duplicate call for an index cannot fill the other slot. The shared namespace is object 0, the final array is object 1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load.Pair
open Async (Outcome)
open ModuleImportSpace (namespaceValue result)
open ModuleDynamic (returned)

inductive Reaction where
  | collect (right : Bool)
  | consume
  | notify
  deriving Repr

abbrev Engine := Async.State Reaction

structure Slots where
  first : Option Async.Value := none
  second : Option Async.Value := none
  deriving Repr

def Slots.insert (s : Slots) (right : Bool) (x : Async.Value) : Option Slots :=
  if right then
    if s.second.isNone then some {s with second := some x} else none
  else
    if s.first.isNone then some {s with first := some x} else none

def Slots.complete (s : Slots) : Option (Async.Value × Async.Value) := do
  let some x := s.first | none
  let some y := s.second | none
  return (x,y)

theorem in_order (x y : Async.Value) (reverse : Bool) :
    ∃ s, Slots.insert {} reverse (if reverse then y else x) = some s ∧
      s.complete = none ∧ s.insert reverse x = none ∧
      ∃ t, s.insert (!reverse) (if reverse then x else y) = some t ∧
        t.complete = some (x,y) := by
  cases reverse <;> exact ⟨_,rfl,rfl,rfl,_,rfl,rfl⟩

def begin : Option Engine := do
  let e : Engine := {}
  let e ← e.alloc.alloc.alloc.alloc.subscribe 0 (.collect false)
  let e ← e.alloc.subscribe 1 (.collect true)
  let e ← e.alloc.subscribe 2 .consume
  e.alloc.subscribe 5 .notify

def arrayValue := Outcome.fulfilled (.object 1)

structure Partial where
  engine : Engine
  slots : Slots := {}
  history : List Bool := []
  deriving Repr

def collect (p : Partial) : Option Partial := do
  let (.collect right,.fulfilled x) :: rest := p.engine.queue | none
  let e := {p.engine with queue := rest}
  let s ← p.slots.insert right x
  let e ← if s.complete.isSome then e.settle 2 arrayValue else pure e
  let e ← e.settle (if right then 4 else 3) returned
  return ⟨e,s,p.history ++ [right]⟩

def ready (reverse together : Bool) : Option Partial := do
  let e ← begin
  let e ← e.settle (if reverse then 1 else 0) namespaceValue
  let last := if reverse then 0 else 1
  let p ← if together then do
      let e ← e.settle last namespaceValue
      collect {engine := e}
    else do
      let p ← collect {engine := e}
      let e ← p.engine.settle last namespaceValue
      pure {p with engine := e}
  collect p

structure Report where
  notices : List Outcome
  state : Engine
  deriving Repr

def after (p : Partial) (passed : Bool) : Option Report := do
  let [(.consume,r)] := p.engine.queue | none
  guard (r = arrayValue)
  let e := {p.engine with queue := []}
  let e ← e.settle 5 (result passed)
  let [(.notify,r)] := e.queue | none
  let e := {e with queue := []}
  return ⟨[r],← e.settle 6 returned⟩

structure Collected (reverse : Bool) (p : Partial) : Prop where
  order : p.history = [reverse,!reverse]
  values : p.slots.complete = some (.object 0,.object 0)
  first : p.engine.lookup 0 = some (.settled namespaceValue)
  second : p.engine.lookup 1 = some (.settled namespaceValue)
  aggregate : p.engine.lookup 2 = some (.settled arrayValue)
  firstThen : p.engine.lookup 3 = some (.settled returned)
  secondThen : p.engine.lookup 4 = some (.settled returned)
  pending : p.engine.queue = [(.consume,arrayValue)]
  quiet : p.engine.unhandled = []

structure Reported (passed : Bool) (r : Report) : Prop where
  calledOnce : r.notices = [result passed]
  handler : r.state.lookup 5 = some (.settled (result passed))
  done : r.state.lookup 6 = some (.settled returned)
  quiet : r.state.unhandled = []
  empty : r.state.queue = []

theorem scheduled (reverse together : Bool) :
    ∃ p, ready reverse together = some p ∧ Collected reverse p := by
  cases reverse <;> cases together <;>
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem reported (passed : Bool) {reverse together p} (h : ready reverse together = some p) :
    ∃ r, after p passed = some r ∧ Reported passed r := by
  cases reverse <;> cases together <;> cases h <;> cases passed <;>
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

end JsProof.Test262.DynamicOption.Load.Pair
