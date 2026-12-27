import Test262AsyncGeneratorGetterAfter

/-!
The blocked route reaches inspection exactly when the initial assertions succeeded. The alternative ending at a failed first assertion is in denied_run. Every route reaching the faulty constructor records the same single access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values
open PromiseMethod (Job)

inductive Way where
  | unopened
  | completed
  | yielding (skip v : Datum) (last : Expected)
  deriving Repr

structure Route where
  source : Poison
  way : Way
  message : Text
  deriving Repr

def Route.program (r : Route) : Program :=
  match r.way with
  | .unopened => ⟨r.source,.unopened,r.message⟩
  | .completed => blocked r.source firstExpected r.message
  | .yielding skip v last => rescued r.source skip v last r.message

def Way.early : Way → List Job
  | .unopened => []
  | .completed => [wake,woke]
  | .yielding _ v _ => [generatorYield,returnRequest,catchReturn v,assimilate,forward]

def Way.target : Way → Nat
  | .unopened => 2
  | .completed => 5
  | .yielding .. => 4

def Way.input : Way → Async.Outcome
  | .yielding .. => nextResult 6
  | _ => .rejected (.object 5)

def Way.probe (w : Way) := reaction w.target w.input

def Route.before (r : Route) : State :=
  match r.way with
  | .unopened => r.program.first
  | .completed => issued r.source r.message
  | .yielding _ v _ => recovered r.program v

theorem caught_before_adoption (src : Poison) (skip v : Datum) (last : Expected) (msg : Text) :
    let p := rescued src skip v last msg
    let s := catching p v
    Path p p.first [generatorYield,returnRequest] s ∧
    s.client.heap = invoked src.message ∧ s.client.caught = some 5 ∧
    s.world.tasks.lookup 6 = some (.pending []) ∧
    s.world.tasks.lookup 3 = some (.pending [.reaction (pair 4) marker]) ∧
    s.world.tasks.queue = [catchReturn v,assimilate] := by
  exact ⟨.step ⟨[],rfl⟩ (first_yield src skip v last msg)
    (.step ⟨[],rfl⟩ (abrupt_lookup src skip v last msg) .empty),rfl,rfl,rfl,rfl,rfl⟩

theorem return_before_forward (src : Poison) (skip v : Datum) (last : Expected) (msg : Text) :
    let p := rescued src skip v last msg
    let s := catching p v
    Path p s [catchReturn v,assimilate,forward] (recovered p v) ∧
    (returned p v).world.tasks.lookup 6 = some (.settled (nextResult 6)) ∧
    (returned p v).world.tasks.queue = [assimilate] ∧
    (attached p v).world.tasks.queue = [forward] ∧
    (recovered p v).world.tasks.lookup 3 = some (.settled (nextResult 6)) ∧
    (recovered p v).world.tasks.lookup 8 = some (.settled Async.unitResult) ∧
    (recovered p v).client.result = some ⟨6,v,true⟩ ∧ (recovered p v).client.caught = some 5 := by
  exact ⟨.step ⟨[assimilate],rfl⟩ (local_return src skip v last msg)
    (.step ⟨[],rfl⟩ (dispatched src skip v last msg)
    (.step ⟨[],rfl⟩ (forwarded src skip v last msg) .empty)),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Path.append {p : Program} {s t u : State} {js ks : List Job}
    (head : Path p s js t) (tail : Path p t ks u) : Path p s (js ++ ks) u := by
  induction head with
  | empty => exact tail
  | step queued handled _ ih => exact .step queued handled (ih tail)

theorem Route.path (r : Route) :
    Path r.program r.program.first r.way.early r.before := by
  obtain ⟨src,way,msg⟩ := r
  cases way with
  | unopened => exact .empty
  | completed => exact late_path src msg
  | yielding skip v last =>
    exact (caught_before_adoption src skip v last msg).1.append
      (return_before_forward src skip v last msg).1

theorem Route.inspection (r : Route) :
    r.before.world.tasks.queue = [r.way.probe] ∧
    r.before.client.heap = invoked r.source.message ∧
    r.before.world.host.checks = true ∧ r.before.world.host.reports = [] ∧
    r.before.world.tasks.unhandled = [] := by
  obtain ⟨src,way,msg⟩ := r
  cases way <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def Route.tests (r : Route) : List Test :=
  let text := Test.mk (.text r.source.message) (.text r.message)
  match r.way with
  | .unopened => [text]
  | .completed => [⟨.flag true,.flag true⟩,text]
  | .yielding _ v last => text :: (Output.mk 6 v true).tests last

theorem Route.decoded (r : Route) :
    decode r.program (pop r.before).client r.way.probe =
      some (r.before.client.observe r.way.target r.tests) := by
  obtain ⟨src,way,msg⟩ := r
  cases way <;> rfl

end JsProof.Test262.AsyncGeneratorGetter
