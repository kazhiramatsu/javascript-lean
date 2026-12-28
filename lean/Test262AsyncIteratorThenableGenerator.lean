import Test262AsyncIteratorThenableRead

/-!
Resume a synchronous generator at yield in a guarded block. The
first request must suspend before finally. The return request injects
a return completion at that continuation. Its cleanup increments the
lexical counter through the ordinary generator control machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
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
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

set_option exponentiation.threshold 4096

def actor := IteratorCells.Id.control
def expectedObject := IteratorCells.Id.expected
def thenMethod := IteratorCells.Id.throwFn
def returnMethod := IteratorCells.Id.species
def thenKey := key "then"

namespace Producer
open GeneratorControl (Send)

def statements : GeneratorControl.Block :=
  .attempt (.act (.pause (.atom (.name "inputThenable"))) .done) none .done
    (.act (.count "finallyCounter" 1) .done) .done

def initial (h : Memory) : GeneratorControl.State :=
  {memory:={
    heap:=⟨h.nodes,()⟩,vars:=[("input",.object source),("inputThenable",.object actor),
      ("finallyCounter",ArrayFrom.index 0)]
    generator:="createInput",active:=some source,body:=statements,constructors:=[]}}

def next : Send := ⟨"input",.next,GeneratorControl.undef⟩
def leave : Send := ⟨"input",.leave,GeneratorControl.undef⟩

def count (s : GeneratorControl.State) := s.memory.lookup [] "finallyCounter"

def yielded (h : Memory) : Option (ObjectId × GeneratorControl.State) := do
  let (o,s) ← next.invoke (initial h)
  let .answer id v false := o.output | none
  guard (v = .object actor)
  return (id,s)

def finish (s : GeneratorControl.State) : Option GeneratorControl.State := do
  let (o,t) ← leave.invoke s
  let .answer _ _ true := o.output | none
  return t

theorem first {h id s} (ok : yielded h = some (id,s)) :
    ∃ o, GeneratorControl.Invoked (initial h) next (o,s) ∧
      o.output = .answer id (.object actor) false := by
  obtain ⟨⟨o,t⟩,step,rest⟩ := unpack ok
  refine ⟨o,?_⟩
  dsimp only at rest
  cases result : o.output with
  | thrown => rw [result] at rest;cases rest
  | answer j v b =>
    cases b with
    | true => rw [result] at rest;cases rest
    | false =>
      rw [result] at rest
      obtain ⟨_,checked,hit⟩ := unpack rest
      cases hit
      unfold guard at checked
      split at checked
      · next equal => cases equal;exact ⟨GeneratorControl.invoked_iff.mp step,rfl⟩
      · cases checked

theorem closed {s t} (ok : finish s = some t) :
    ∃ o i v, GeneratorControl.Invoked s leave (o,t) ∧ o.output = .answer i v true := by
  obtain ⟨⟨o,u⟩,step,rest⟩ := unpack ok
  dsimp only at rest
  cases result : o.output with
  | thrown => rw [result] at rest;cases rest
  | answer j v b =>
    rw [result] at rest
    cases b with
    | false => cases rest
    | true => cases rest;exact ⟨_,_,_,GeneratorControl.invoked_iff.mp step,result⟩

theorem increment (h : Memory) :
    ∃ i s t, yielded h = some (i,s) ∧ count s = some (ArrayFrom.index 0) ∧
      finish s = some t ∧ count t = some (ArrayFrom.index 1) ∧ t.status = .completed := by
  refine ⟨h.nodes.length,_,_,rfl,rfl,rfl,rfl,rfl⟩

end Producer
end JsProof.Test262.AsyncIteratorThenable
