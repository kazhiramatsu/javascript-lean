import Test262AsyncIteratorThisCallback

/-!
Reuse the intrinsic-array loop and the promise reaction machine.
Each mapper invocation is made with exactly the value and index.
Completing its ordinary async function body produces a fulfilled
undefined promise. The next write runs only in the ensuing reaction.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThis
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
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorConstruct (Active World Trace Event store ready pull write unit delivered)
open ArrayCallback (bindThis BindsThis)

def arguments (x : V) (k : Nat) := [x,ArrayFrom.index k]

def expected : List Nat → Nat → AsyncIteratorConstruct.Log
  | [],_ => []
  | x::xs,k => arguments (ArrayFrom.index x) k :: expected xs (k+1)

def dispatch (strict : Bool) (c : Loop) (s : World) (a : Active) (dst k : Nat)
    (v : V) : Option World := do
  let args := arguments v k
  let h ← invocation strict c a.heap args
  let t := store s {a with heap:=h,calls:=a.calls ++ [args]}
  ready t dst (.element k) unit

def step (strict : Bool) (c : Loop) (s : World) (src dst : Nat) (event : Event)
    (out : Async.Outcome) : Option World := do
  let a ← s.extra.state.current
  match event with
  | .answer k =>
    let .item v done ← s.answer src out | none
    if done then return ← AsyncIteratorConstruct.finish s a dst k
    let .scalar d := v.value | none
    dispatch strict c s a dst k (.primitive d)
  | .element k =>
    guard (decide (out = unit))
    write s a dst k .undef
  | .verify _ [] =>
    guard (decide (out = delivered src))
    guard (a.exhausted && !a.heap.extra.bad)
    s.settle dst unit
  | _ => none

def model (strict : Bool) (c : Loop) : AsyncIteratorReject.Assertion.Model AsyncIteratorConstruct.Input Event Trace :=
  ⟨{},fun _ _ _ => none,step strict c,some⟩

def Loop.engine (c : Loop) (strict : Bool) :=
  AsyncFromSync.engine (AsyncIteratorReject.Assertion.handle (model strict c))

def Loop.start (c : Loop) : Option World := do
  let input := AsyncIteratorConstruct.Input.array c.values
  let a ← AsyncIteratorConstruct.setup .intrinsic input []
  guard (a.heap.nodes.length = 22)
  let a := {a with heap:=extend a.heap}
  let t : World := {extra:={state:={}}}
  let (main,t) := allocate t
  let (dst,t) := allocate t
  let u ← pull (store t a) a dst 0
  waitOn u dst main (.step (.verify ⟨input,[],false⟩ []))

variable {strict : Bool} {c : Loop} {s t : World} {a : Active} {src dst k : Nat} {v : V}

theorem dispatched (ok : dispatch strict c s a dst k v = some t) :
    ∃ self h, BindsThis box IteratorCells.Id.global a.heap strict c.receiver self h ∧
      (∀ p, p ∈ c.claims → Correct h self p) ∧
      ready (store s {a with heap:=h,calls:=a.calls ++ [arguments v k]})
        dst (.element k) unit = some t := by
  obtain ⟨h,ran,ok⟩ := unpack ok
  obtain ⟨self,_,_,_,hit,observed⟩ := confirmed ran
  exact ⟨self,h,hit,observed,ok⟩

theorem resumed (found : s.extra.state.current = some a) :
    step strict c s src dst (.element k) unit = write s a dst k .undef := by
  unfold step;rw [found];rfl

theorem applied_at {x : Nat} {out}
    (found : s.extra.state.current = some a)
    (got : s.answer src out = some (.item (.num x) false)) :
    step strict c s src dst (.answer k) out = dispatch strict c s a dst k (ArrayFrom.index x) := by
  unfold step;rw [found,got];rfl

theorem checked_element {xs : List Nat} {i x ys} (seen : xs.drop i = x::ys) (k : Nat) :
    (expected xs k).drop i = arguments (ArrayFrom.index x) (k+i) :: expected ys (k+i+1) := by
  induction xs generalizing i k with
  | nil => cases i <;> cases seen
  | cons a xs ih =>
    cases i with
    | zero => cases seen;rfl
    | succ i =>
      rw [expected,List.drop_succ_cons]
      rw [ih seen (k+1),Nat.add_right_comm];rfl
end JsProof.Test262.AsyncIteratorThis
