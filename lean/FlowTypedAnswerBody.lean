import Test262TypedAnswer
import FlowTypedCallbackKeys
import FlowTypedCallbackCalled
import FlowTypedCallbackBody
import FlowCallbackBatch

/-! Scalar callback bodies can return a constant, fresh identity, strict
argument comparison, or one of two values controlled by a counter.
Only actual calls increment the counter. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerComposition
open TypedAnswer
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open ByteConversions (Column)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {t : Trial} {xs : Column} {out : Trail Nat} {a : Snapshot}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {b : TypedAnswer.Batch} {k : Family}
open GeneratorMeta (V flag)
open Flow.Linear (insist ask ask_eq continue_eq test)
open Flow.Linear.Query (Op eval)

def response (prior : Nat) (args : List V) : TypedAnswer.Body → Flow.Linear.Query.Op V
  | .fixed x => .done x
  | .fresh true => .done (.symbol (TypedAnswer.base + prior))
  | .fresh false => .done (.object (TypedAnswer.base + prior))
  | .matchArg x =>
    match args with
    | v::_ => .done (flag (Objects.ArraySearch.equal .indexOf v (.primitive x)))
    | [] => .blocked "missing first argument"
  | .count ordinal yes no => .done (if prior+1 = ordinal then yes else no)

theorem response_eq (i : Nat) (args : List V) (x : TypedAnswer.Body) :
    eval (response i args x) = x.answer i args := by
  cases x with
  | fixed | count => rfl
  | matchArg => cases args <;> rfl
  | fresh symbol => cases symbol <;> rfl

def body : Flow.Callback.Entry.Body Nat Trial :=
  fun trial call =>
    insist (decide (call.callback = .object callbackId ∧ call.thisArg = .undef)) <|
      .read fun h => ask (response h.extra call.args trial.body) fun value =>
        .write {h with extra := h.extra + 1} (.done (.normal value))

theorem body_eq (t : Trial) (arg : Objects.ArrayCallback.Invocation) (h : TypedAnswer.Memory) :
    effect (body t arg) h = TypedAnswer.invoke t.body h arg := by
  rw [body,test,TypedAnswer.invoke]
  apply continue_eq; intro
  rw [Flow.Linear.effect,ask_eq,response_eq]
  apply continue_eq; intro; rfl

def read (xs : Column) : Flow.Callback.Typed.Read Nat :=
  fun _ i => TypedCallback.original xs i

theorem supported (t : Trial) (xs : Column) :
    Flow.Callback.Typed.Supports body t (read xs) (t.plan xs) :=
  ⟨fun _ _ _ => rfl,body_eq t⟩

end JsProof.Test262.TypedAnswerComposition
