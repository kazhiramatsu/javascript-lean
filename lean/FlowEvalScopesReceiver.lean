import FlowEvalScopesNested
import Test262EvalScopesThis

/-!
Receiver evaluation distinguishes a top-level call, an ordinary
function call and an indirect call. If the observation uses a global
cell, it is updated only after restoring the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalScopesComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str flag)
open Objects.Compound
open EvalScopes (State context evaluator)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : State} {caller direct strict : Bool} {text : Text}
  {v : V} {name : String}
open EvalScopes (Query Route)
variable {kind : Route} {q : Query}
open EvalScopes (Source LabelTest labelled literal assertion testcase)
variable {p : LabelTest}


open EvalScopes (ThisCase implicitThis globalThis)
variable {test : ThisCase}

def callerFrame (caller : Bool) (p : ThisCase) : Code State Unit :=
  if p.routine then call 1 caller else .done ()

theorem caller_eq (caller : Bool) (p : ThisCase) :
    store (callerFrame caller p) p.initial = some (p.entry caller) := by
  rw [callerFrame,ThisCase.entry]
  cases p.routine <;> rfl

def save (p : ThisCase) (v : V) : Code State Unit :=
  (restore p.initial).bind fun _ =>
    if p.routine then update "thisValue" v else .done ()

theorem save_eq (p : ThisCase) (v : V) (s : State) :
    store (save p v) s = p.restore s v := by
  rw [save,store_prefix (restore_eq ..),ThisCase.restore]
  dsimp only
  cases p.routine with
  | true => exact update_eq ..
  | false => rfl

def receiverTest (caller : Bool) (p : ThisCase) : Code State Unit :=
  insist (EvalScopes.checkKind p.call .receiver) <|
    (callerFrame caller p).bind fun _ =>
      (invoke caller p.call.route p.call.text).bind fun v =>
        (save p v).bind fun _ => insist (Properties.same v p.expected) <|
          .read fun t => require (t.slot "thisValue" = p.slot) (.done ())

theorem receiverTest_eq (caller : Bool) (p : ThisCase) :
    store (receiverTest caller p) p.initial = EvalScopes.thisRun caller p := by
  rw [receiverTest,store_test,EvalScopes.thisRun]
  apply continue_eq
  intro _
  rw [store_prefix (caller_eq ..)]
  apply store_on (invoke_eq ..)
  intro v s
  apply store_after (save_eq ..)
  intro t
  rw [store_test]
  apply continue_eq
  intro _
  rw [store_read,store_require];rfl

theorem receiverTest_iff :
    Trace (receiverTest caller test) test.initial () t ↔ EvalScopes.ThisChecked caller test t := by
  rw [Trace,store_trace,receiverTest_eq,EvalScopes.this_iff]

theorem receiver_value (hit : Trace (receiverTest caller test) test.initial () t) :
    test.expected = if test.call.direct && test.routine then implicitThis caller else globalThis :=
  (receiverTest_iff.mp hit).value

end JsProof.Test262.EvalScopesComposition
