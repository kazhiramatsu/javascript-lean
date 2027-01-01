import FlowPromiseNative
import FlowAsyncPromiseMethodScript
import Test262AsyncPromiseResolveLaunch

/-!
A captured resolver evaluates its argument even when its token has
already been used. Record the stores immediately before and after that
call, then write the returned undefined to the assignment target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseResolveComposition
open AsyncPromiseResolve
open PromiseMethod (World Job Pair Call)
open PromiseMethodComposition (Small)
open PromiseNative (returned changed)
open Flow.Linear (Code effect expansion store fetch insist)


def invoke (cap : Pair) (request : Async.Outcome) : Small Async.Value :=
  (PromiseNative.attempt cap request).bind fun _ => .done Async.undef

theorem invoke_eq (cap : Pair) (request : Async.Outcome) (s : World) :
    effect (invoke cap request) s = resolver s cap request := by
  rw [invoke,Flow.Linear.resume,PromiseNative.attempt_eq]
  rfl

def write (cap : Pair) (request : Request) : Small Receipt :=
  .read fun s => insist (decide (s.read "returnValue" = some (.scalar .null))) <|
    (PromiseMethodComposition.evaluate {} request.argument).bind fun v => .read fun entered =>
      let req := Async.outcome request.reject v
      (invoke cap req).bind fun result => .read fun exited =>
        .write (exited.bind "returnValue" (.value result)) <|
          .done ⟨cap,req,entered,exited,result⟩

theorem write_eq (cap : Pair) (request : Request) (s : World) :
    effect (write cap request) s =
      (assign s cap request).map (fun r => (r,r.written)) := by
  rw [write,effect,Flow.Linear.test,assign]
  cases decide (s.read "returnValue" = some (.scalar .null)) with
  | false => rfl
  | true =>
    dsimp only [guard,ite_true,pure,Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,returned (PromiseMethodComposition.evaluate_exact ..)]
    cases s.eval {} request.argument with
    | none => rfl
    | some a =>
      obtain ⟨v,t⟩ := a
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [effect,Flow.Linear.sequence,invoke_eq]
      cases resolver t cap (Async.outcome request.reject v) <;> rfl

theorem write_iff {s : World} {cap : Pair} {req : Request} {r : Receipt} :
    Flow.VM.Trace expansion (Flow.VM.start (write cap req) s)
      (Flow.VM.start (.done r) r.written) ↔ Assigned s cap req r := by
  rw [Flow.Linear.trace_iff,write_eq,← assign_iff]
  constructor
  · cases assign s cap req with
    | none => exact fun h => nomatch h
    | some u => intro h; cases h; rfl
  · intro h; rw [h]; rfl

def assertWrite (expected : Values.Datum) : Small Bool :=
  (PromiseMethodComposition.test {} (.same (.read "returnValue") (.literal expected))).bind
    fun ok => .read fun s => .write (s.check ok) (.done ok)

theorem assertWrite_eq (expected : Values.Datum) (s : World) :
    effect (assertWrite expected) s = assertion s expected := by
  rw [assertWrite,Flow.Linear.sequence,PromiseMethodComposition.test,Flow.Linear.action]
  rfl

end JsProof.Test262.AsyncPromiseResolveComposition
