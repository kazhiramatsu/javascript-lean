import Test262AsyncIteratorRejectSelect
import Test262GeneratorControlRequest
import Test262AsyncGeneratorQueueRequest

/-!
A sync generator throws during the cached next call. The built-in
adapter rejects its capability. An async generator rejects its own
request during AsyncGeneratorCompleteStep. In both cases the factory
awaits the rejection without attempting an extra iterator close.
Errors before the first await settle the public promise immediately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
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
open Assertion (Constructor Placement Case)
open KeyedTable.Read (Atom)

open Assertion (allocate waitOn)

def syncInitial : GeneratorControl.State :=
  { memory:={
      heap:=⟨[{}],()⟩, vars:=[("input",.object 0)], active:=some 0
      generator:="generateInput",constructors:=[]
      body:=.act (.raise (.construct "Test262Error")) .done } }

def send : GeneratorControl.Send := ⟨"input",.next,GeneratorControl.undef⟩

def syncRequest : Option AsyncFromSync.Step := do
  let (observation,t) ← send.invoke syncInitial
  let .thrown v := observation.output | none
  guard (t.memory.caught v "Test262Error")
  return AsyncFromSync.adapter {next:=.callThrows .testError} ⟨.next,none⟩

theorem sync_throw :
    ∃ o t, GeneratorControl.Invoked syncInitial send (o,t) ∧
      t.status = .completed ∧ o.output = .thrown (.object 1) ∧
      t.memory.caught (.object 1) "Test262Error" = true ∧
      syncRequest = some ⟨[.call ⟨.next,none⟩],.reject .testError⟩ := by
  cases eq : send.invoke syncInitial with
  | none => contradiction
  | some pair =>
    obtain ⟨o,t⟩ := pair
    refine ⟨o,t,GeneratorControl.invoked_iff.mp eq,?_⟩
    have typed : ∃ a b, send.invoke syncInitial = some (a,b) ∧ b.status = .completed ∧
        a.output = .thrown (.object 1) ∧ b.memory.caught (.object 1) "Test262Error" = true := by
      unfold GeneratorControl.Send.invoke
      dsimp only
      exact ⟨_,_,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,_,done,terminal,error,ctor⟩ := typed
    cases Option.some.inj (done.symm.trans eq)
    exact ⟨terminal,error,ctor,rfl⟩

def asyncRequest (id : Nat) : Option Async.Outcome := do
  let .answer .completed r :=
    (AsyncGeneratorQueue.beginRequest id (.start .trap) .next).command | none
  return r.result id

theorem async_throw (id : Nat) : asyncRequest id = some (.rejected (.testError (2*id))) :=
  rfl

abbrev Record := List (Nat × Origin)
abbrev World := Assertion.World Subject Bool Record

def first (s : World) (subject : Nat) (isAsync : Bool) : Option World := do
  if isAsync then
    let (id,s) := allocate s
    let t ← s.settle id (← asyncRequest id)
    waitOn t id subject (.step true)
  else
    let (id,t) ← s.submit ⟨.next,none⟩ (← syncRequest)
    waitOn t id subject (.step false)

def launch (s : World) (subject : Nat) (x : Subject) : Option World := do
  let reason ← x.locate
  let t := {s with extra:={s.extra with state:=s.extra.state ++ [(subject,reason)]}}
  match reason with
  | .generator isAsync => first t subject isAsync
  | other => t.settle subject (other.error.failure subject)

def resume (s : World) (src subject : Nat) (isAsync : Bool) (r : Async.Outcome) :
    Option World := do
  if isAsync then
    guard (r = .rejected (.testError (2*src)))
  else
    let .reject .testError ← s.answer src r | none
  s.settle subject r

def model : Assertion.Model Subject Bool Record := {initial:=[],launch,step:=resume}

theorem immediate {s t : World} {id x js}
    (pending : s.tasks.lookup id = some (.pending js))
    (ok : launch s id x = some t)
    (early : ∀ a, x.locate ≠ some (.generator a)) :
    ∃ cause, x.locate = some cause ∧
      t.tasks.lookup id = some (.settled (cause.error.failure id)) ∧
      t.extra.state = s.extra.state ++ [(id,cause)] := by
  obtain ⟨cause,hit,rest⟩ := unpack ok
  have supplied : (cause.error.failure id).supported = true := rfl
  have settled := Async.State.settle_pending pending _ supplied
  refine ⟨cause,hit,?_⟩
  cases cause with
  | generator a => exact False.elim (early a hit)
  | _ =>
    obtain ⟨_,did,eq⟩ := unpack rest
    cases Option.some.inj (did.symm.trans settled)
    cases eq
    exact ⟨Async.State.put_here _ _ _,rfl⟩
end JsProof.Test262.AsyncIteratorReject
