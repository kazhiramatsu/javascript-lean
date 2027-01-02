import FlowResizeCallbackRoster
import FlowLinearIsolate
import FlowTypedViewLengthFile
import Test262IteratorAttemptStage
import Test262TypedRABAttemptStage

/-! An attempt is made at the first callback. The closure sees the
selected index and receiver but cannot see the typed result buffer. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
abbrev Source := IteratorResizeCallback.State
abbrev Request := IteratorAttempt.Frame
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open Flow.Linear (fetch lookup_eq continue_eq require_eq isolate isolate_eq)

def ordinary : Entry.Body Source Request :=
  fun frame arg =>
    require (arg.callback = frame.callback) <|
      fetch (indexArg frame.method.folds arg.args) fun idx =>
        .read fun h => .write {h with extra := h.extra.push frame.change idx}
          (.done (.normal (frame.attempt.answer.value idx)))

theorem ordinary_eq (q : Request) (arg : Objects.ArrayCallback.Invocation) (h : Memory) :
    effect (ordinary q arg) h = q.invoke h arg := by
  rw [ordinary,require_eq,IteratorAttempt.Frame.invoke]
  apply continue_eq; intro
  exact lookup_eq (fun _ => rfl)

theorem ordinary_ok (q : Request) : Entry.Implements ordinary q q.ops := ordinary_eq q

def typed : Entry.Body TypedRABAttempt.State Request :=
  fun frame arg => .read fun h =>
    (isolate (TypedRABAttempt.project h) (ordinary frame arg)).bind fun pair =>
      .write ⟨pair.2.nodes,⟨pair.2.extra.logRev,h.extra.output⟩⟩ (.done pair.1)

theorem typed_eq (q : Request) (arg : Objects.ArrayCallback.Invocation) (h : TypedRABAttempt.Memory) :
    effect (typed q arg) h = TypedRABAttempt.invoke q h arg := by
  rw [typed,Flow.Linear.effect,Flow.Linear.sequence,isolate_eq,ordinary_eq,TypedRABAttempt.invoke]
  cases q.invoke (TypedRABAttempt.project h) arg <;> rfl

theorem typed_ok (q : Request) :
    Typed.Supports typed q (TypedRABAttempt.read q) (TypedRABAttempt.machine q) :=
  ⟨fun _ _ _ => rfl,typed_eq q⟩

end JsProof.Test262.ResizeAttempts
