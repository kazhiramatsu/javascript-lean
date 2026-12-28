import Test262ArraySparseFold
import ObjectArrayCallbackTrace

/-!
Invoke the actual callback on each logged call. The finite schedule
may omit an interval only after checking every prototype for keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
def invoke (body : Body) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  match body with
  | .arity count yes no _ => answer h fn.args count yes no
  | .identity m =>
    let [v,.primitive (.number index),.object id] := fn.args | none
    guard (decide (id = source))
    examine h m id (← Arrays.asLength index) v
  | .fold _ seed right fallback _ =>
    let [prev,cur,.primitive (.number index),.object id] := fn.args | none
    guard (decide (id = source))
    fold h right seed.isSome fallback id (← Arrays.asLength index) prev cur

def ops (p : Program) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with
    invoke := invoke p.body
    allocate := ArraySpecies.create IteratorMutate.species }

def request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.body.initial.map Value.primitive⟩

def runMethod (p : Program) (h : Memory) :=
  ArrayCallback.Gap.run (ops p) h (request p) p.input.schedule

variable {p : Program} {h t : Memory} {out : Reply}

theorem ordinary_ops (p : Program) : ArrayCallback.Gap.ordinary (ops p) :=
  ⟨IteratorCells.invoke,IteratorCells.box,(IteratorCells.callback .undef).base.convert,rfl⟩

theorem replay (ok : runMethod p h = some out) :
    Replayed (ops p) h (request p) out := by
  refine ArrayCallback.Gap.run_sound (schedule:=p.input.schedule) ?_ ok
  intro q t prep
  rw [(BranchScripts.same_request prep).1]
  exact ordinary_ops p

theorem event_body {tr : Trail State} {ev fn}
    (ok : ArrayCallback.Executes (ops p) h (request p) tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) :
    ∃ prior result, invoke p.body prior fn = some result := by
  cases ok with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨prior,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    exact ⟨_,_,ran⟩

theorem species {n i out} (ok : (ops p).allocate h i n = some out) :
    ArraySpecies.Creates IteratorMutate.species h i n out :=
  ArraySpecies.create_iff.mp ok

theorem event_arity {tr : Trail State} {ev fn}
    (ok : ArrayCallback.Executes (ops p) h (request p) tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) :
    arity fn.args = some (num (if p.method.folds then 4 else 3)) := by
  rw [argument_count]
  cases ok with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨_,state,_,tick,_,_,run,rfl⟩ := visits.locate mem
    obtain ⟨x,prior,result,probe,planned,_⟩ := ArrayCallback.actual_invocation run called
    rw [ArrayCallback.Loop.callFor,ArrayCallback.Loop.method,(BranchScripts.same_request prep).2]
      at planned
    cases eq : p.method.folds
    · change (if p.method.folds then _ else _) = _ at planned
      rw [eq] at planned
      cases planned
      rfl
    · change (if p.method.folds then _ else _) = _ at planned
      rw [eq] at planned
      cases acc : state.accumulator <;> rw [acc] at planned <;> cases planned
      rfl
end JsProof.Test262.ArraySparse
