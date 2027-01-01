import FlowTypedCallbackCalled
import FlowTypedCallbackBounded
import FlowCallbackReceiver
import FlowLinearAsk
import FlowLinearOptional
import FlowLinearGuard
import Test262TypedCallbackTrace

/-! Compile a callback body before attaching it to the receiver.
Integer arithmetic follows the parsed numeric kind and its exact bound.
A thrown completion commits the recorded frame too. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackComposition
open TypedCallback
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Prepared)
open GeneratorMeta (V)
open Objects.ArrayCallback (Trail)
open Flow.Linear (Code effect sequence ask ask_eq fetch insist continue_eq)
open Flow.Linear.Query (eval)
open TypedArrayStates (callbackId)

def result (args : List V) : Answer → Flow.Linear.Query.Op (Objects.Completion V)
  | .give v => .done (.normal (.primitive v))
  | .throwTest => .done (.throwValue (.object errorId))
  | .accumulator minus big =>
    match args with
    | .primitive (.big x) :: _ => insist big
      (.done (.normal (.primitive (.big (if minus then x-1 else x+1)))))
    | .primitive (.number x) :: _ => insist (!big) <|
      fetch (ByteConversions.integer (.number x)) fun n =>
        Flow.Linear.require (n.natAbs < 2^53)
          (.done (.normal (.primitive (.number (.ofInt (if minus then n-1 else n+1))))))
    | _ => .blocked "missing numeric accumulator"

theorem result_eq (args : List V) (a : Answer) : eval (result args a) = a.run args := by
  cases a with
  | give | throwTest => rfl
  | accumulator minus big =>
    cases args with
    | nil => rfl
    | cons x _ =>
      cases x with
      | object | symbol => rfl
      | primitive d =>
        cases d with
        | big => cases big <;> rfl
        | number x =>
          cases big with
          | true => rfl
          | false =>
            rw [result,Answer.run,Flow.Linear.Query.test]
            change eval (fetch (ByteConversions.integer (.number x)) _) =
              (ByteConversions.integer (.number x) >>= _)
            rw [Flow.Linear.Query.lookup]
            apply continue_eq
            intro n
            rw [Flow.Linear.Query.eval,Flow.Linear.require_eq]
            cases (guard (n.natAbs < 2^53) : Option Unit) <;> rfl
        | _ => rfl

def respond (strict : Bool) : Flow.Callback.Entry.Body Log Call := fun c call =>
  insist (decide (call.callback = .object callbackId)) <|
  (Flow.CallbackReceiver.bind noBox globalId strict call.thisArg).bind fun receiver =>
    ask (result call.args c.answer) fun answer =>
      .read fun t =>
        .write {t with extra := {t.extra with frames := ⟨call,receiver⟩::t.extra.frames}}
          (.done answer)

theorem respond_eq (strict : Bool) (c : Call) (call : Objects.ArrayCallback.Invocation)
    (h : Memory) : effect (respond strict c call) h = invoke strict c h call := by
  rw [respond,Flow.Linear.test,invoke]
  apply continue_eq; intro
  rw [sequence,Flow.CallbackReceiver.bind_eq]
  apply continue_eq; rintro ⟨v,t⟩
  rw [ask_eq,result_eq]
  apply continue_eq; intro; rfl

def read (p : TypedCallback.Program) (k : Element) (f : Factory) (little : Bool)
    (mem : Objects.DataViews.Bytes) : Flow.Callback.Typed.Read Log :=
  fun _ i => some ((p.sample.snapshot k f little mem).value i)

theorem supported {p : TypedCallback.Program} {k : Element} {f : Factory} {little : Bool}
    {mem : Objects.DataViews.Bytes} (ready : Prepared p.sample k f little mem)
    (strict : Bool) (c : Call) :
    Flow.Callback.Typed.Supports (respond strict) c (read p k f little mem)
      (machine p strict c) :=
  ⟨fun _ i ok => (readback (p:=p) ready i ok).symm,respond_eq strict c⟩

end JsProof.Test262.TypedCallbackComposition
