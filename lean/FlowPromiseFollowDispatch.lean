import FlowPromiseFollowFactory
import Test262PromiseFollowObserve

/-! The static method selects exactly one callback after the constructor
checkpoint. The receiver is captured using the callback's strictness.
A throw preserves its error object and prevents a normal return. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFollowComposition
open PromiseFollow
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

def applyBody (r : Ready) (count : Nat) (call : Call) : Code World PromiseFollow.Result :=
  match call.arguments with
  | [x] =>
    match call.body with
    | .skip => .done (success r count)
    | .increment => .done (success r (count+1))
    | .fail =>
      .read fun h =>
        let (answer,t) := PromiseBirth.throwTestError h.heap
        .write {h with heap := t} <| .read fun u =>
          .done {world := u,memory := r.memory,count := count,answer := answer}
    | .record tick _ =>
      .read fun h =>
        let (id,t) := h.fresh .plain (argsObject x)
        .write t <| .read fun u =>
          .done {success r (if tick then count+1 else count) with
            world := u,receiver := some call.receiver,args := some id}
  | _ => .blocked "expected one callback argument"

theorem body_eq (r : Ready) (c : Nat) (call : Call) :
    effect (applyBody r c call) r.world =
      (invoke r c call).map (fun t => (t,t.world)) := by
  obtain ⟨op,body,receiver,args⟩ := call
  rcases args with _|⟨_,_|_⟩
  · rfl
  · cases body <;> rfl
  · rfl

def runBody (r : Ready) (count : Nat) (call : Call) : Query.Op PromiseFollow.Result :=
  (isolate r.world (applyBody r count call)).bind fun pair => .done pair.1

theorem runBody_eq (r : Ready) (c : Nat) (call : Call) :
    eval (runBody r c call) = invoke r c call := by
  rw [runBody,Query.bind,Query.run,body_eq]
  cases invoke r c call <;> rfl

def method (strict : Bool) (s : Setup) (m : Memory) (count : Nat) (f : Factory) (op : Method) :
    Query.Op Outcome :=
  (execute s m count f).bind fun r =>
    let call := select strict r op s.argument
    (runBody r count call).bind fun t => .done ⟨r,call,t⟩

theorem method_eq (strict : Bool) (s : Setup) (m : Memory) (c : Nat) (f : Factory) (op : Method) :
    eval (method strict s m c f op) = run strict s m c f op := by
  rw [method,Query.bind,execute_eq,run]
  cases finish s m c f with
  | none => rfl
  | some r =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Query.bind,runBody_eq]; rfl

def runProgram (strict : Bool) (p : PromiseFollow.Program) : Query.Op Outcome :=
  (isolate PromiseBirth.initial (prepare p.input)).bind fun setup =>
    method strict setup.1 {} 0 p.factory p.method

theorem program_iff (strict : Bool) (p : PromiseFollow.Program) (o : Outcome) :
    Flow.VM.Trace expansion (Flow.VM.start (runProgram strict p) ()) (Flow.VM.start (.done o) ()) ↔
      Runs strict p.start {} 0 p.factory p.method o := by
  rw [Query.trace,runProgram,Query.bind,Query.run,prepare_eq,← run_iff]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [method_eq]; rfl

end JsProof.Test262.PromiseFollowComposition
