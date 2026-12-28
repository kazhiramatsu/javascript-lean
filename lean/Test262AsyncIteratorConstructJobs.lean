import Test262AsyncIteratorConstructObserve

/-!
The caller installs its next await only after all assertions on the
previous result succeed. A rejected operation must pass the ordinary
async constructor checker, including when a length setter throws
after an iterator has been consumed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

def trials (b : Builder) (s : World) (main : Nat) : List Trial → Option World
  | [] => settle s main unit
  | x::xs => do
    let (id,u) := allocate s
    let t ← launch b u id x.input
    waitOn t id main (.step (.verify x xs))

def step (b : Builder) (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    Option World := do
  let a ← s.extra.state.current
  match event with
  | .answer k => answer s a src dst k out
  | .element k =>
    let .fulfilled (.scalar d) := out | none
    write s a dst k (.primitive d)
  | .promise k i => receive s a dst k i out
  | .closed => settle s dst (failed dst)
  | .verify x xs => trials b (← inspect s src out x) dst xs

def model (b : Builder) : AsyncIteratorReject.Assertion.Model Input Event Trace :=
  ⟨{},launch b,step b,some⟩

def Program.engine (p : Program) :=
  AsyncFromSync.engine (AsyncIteratorReject.Assertion.handle (model p.builder))

def Program.start (p : Program) : Option World := do
  match p.body with
  | .rejected cs => AsyncIteratorReject.Assertion.start (model p.builder) cs
  | .fulfilled xs =>
    let (id,s) := allocate (α:=Input) (β:=Event) (σ:=Trace) {extra:={state:={}}}
    attach (← trials p.builder s id xs) id .report

def Body.approvals : Body → List Constructor
  | .rejected cs => cs.map Case.expected
  | _ => []

def Body.successes : Body → Nat
  | .fulfilled xs => xs.length
  | _ => 0

def Body.active : Body → Bool
  | .rejected cs => !cs.isEmpty
  | .fulfilled xs => !xs.isEmpty

def expectedCloses (p : Program) : Nat :=
  match p.builder,p.body with
  | .fixed _,.rejected cs =>
    (cs.filter fun c => match c.subject with | .array _ => true | _ => false).length
  | _,_ => 0

def success (s : World) : Bool :=
  match s.tasks.lookup 0 with
  | some (.settled o) => decide (o = unit)
  | _ => false

def valid (p : Program) (s : World) : Bool :=
  p.body.active && s.active.isNone && s.tasks.unhandled.isEmpty && success s &&
    decide (s.extra.reports = [[]]) && decide (s.extra.approvals = p.body.approvals) &&
    decide (s.extra.state.checked = p.body.successes) &&
    decide (s.extra.state.closes = expectedCloses p)

theorem preserved_failure (b : Builder) (s : World) (src dst : Nat) (out : Async.Outcome)
    (a : Active) (present : s.extra.state.current = some a) :
    step b s src dst .closed out = settle s dst (failed dst) := by
  unfold step;rw [present];rfl

theorem length_not_closed {p : Program} (s : World)
    (ok : valid p s = true)
    (ordinary : (∀ x, p.builder ≠ .fixed x)) : s.extra.state.closes = 0 := by
  have closes := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [closes];unfold expectedCloses
  cases eq : p.builder with
  | fixed n => exact False.elim (ordinary n eq)
  | _ => rfl
end JsProof.Test262.AsyncIteratorConstruct
