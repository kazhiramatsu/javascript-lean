import FlowAsyncPromiseInvokeClose

/-!
A failed resolve lookup precedes iteration. Failed acquisition cannot
step the iterator. Once an item has been produced, only the selected
failure path can reach the return lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInvokeComposition
open AsyncPromiseInvoke
open AsyncPromiseIter (Event Ledger Batch)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)
open Flow.Linear.Record (notes record notes_eq record_eq)

def afterStep (op : AsyncPromiseIter.Op) (c : Invocation) (fn : Callable) (it : Open) :
    Recording (Stage × Reason) :=
  (notes ([.enter,.nextGet,.advance] ++ AsyncPromiseIter.increment it.countNext ++
    [.doneGet,.valueGet])).bind fun _ =>
    (nextFailure op c fn it.value).bind fun bad =>
      (finish it.ret (.error bad.2)).bind fun result =>
        match result with
        | .error e => .done (bad.1,e)
        | .ok _ => .blocked "an earlier throw must be preserved"

theorem after_eq (op : AsyncPromiseIter.Op) (c : Invocation) (fn : Callable) (it : Open) :
    effect (afterStep op c fn it) [.resolveGet,.symbolGet] =
      ((attempt op c fn it.value >>= follow it).map (append [])) := by
  rw [afterStep,Flow.Linear.Record.next,Flow.Linear.sequence,next_eq]
  cases attempt op c fn it.value with
  | none => rfl
  | some bad =>
    dsimp only [Option.bind_eq_bind,Option.bind,Option.map,append]
    rw [Flow.Linear.sequence,finish_eq,prior_throw,follow_eq]
    rfl

def first (op : AsyncPromiseIter.Op) (c : Invocation) (input : Input) :
    Recording (Stage × Reason) :=
  (notes [.resolveGet]).bind fun _ =>
    match getResolve c.resolve with
    | .error e => .done (.resolveGet,e)
    | .ok fn =>
      (notes [.symbolGet]).bind fun _ =>
        match getIterator input with
        | .error e => .done (.iteratorGet,e)
        | .ok it => afterStep op c fn it

theorem first_eq (op : AsyncPromiseIter.Op) (c : Invocation) (input : Input) :
    effect (first op c input) [] = (firstFailure op c input).map (append []) := by
  rw [first,Flow.Linear.Record.next,firstFailure]
  cases getResolve c.resolve with
  | error => rfl
  | ok fn =>
    dsimp only
    rw [Flow.Linear.Record.next]
    cases getIterator input with
    | error => rfl
    | ok it => exact after_eq op c fn it

theorem first_iff {op : AsyncPromiseIter.Op} {c : Invocation} {input : Input} {bad : Failure} :
    Flow.VM.Trace expansion (Flow.VM.start (first op c input) [])
      (Flow.VM.start (.done (bad.stage,bad.reason)) bad.log) ↔ Failed op c input bad := by
  rw [Flow.Linear.trace_iff,first_eq,← firstFailure_iff]
  cases firstFailure op c input with
  | none => constructor <;> intro h <;> cases h
  | some v =>
    cases bad
    cases v
    constructor <;> intro h <;> cases h <;> rfl

def capture (f : File) : Code Batch Failure :=
  (isolate [] (first f.operation f.invocation f.input)).bind fun x =>
    .done ⟨x.1.1,x.1.2,x.2⟩

theorem capture_eq (f : File) (b : Batch) :
    effect (capture f) b =
      (firstFailure f.operation f.invocation f.input).map (fun fail => (fail,b)) := by
  rw [capture,Flow.Linear.sequence,Flow.Linear.isolate_eq,first_eq]
  cases firstFailure f.operation f.invocation f.input <;> rfl

end JsProof.Test262.AsyncPromiseInvokeComposition
