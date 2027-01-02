import JModelRadixCall
import FlowClassToPrimitiveExotic
import Test262RadixPoisonRead

/-!
A radix argument can call user code. A throwing valueOf skips every
normal continuation, including for a zero or non-finite receiver.
The constructor lookup after catching the exception uses the new heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RadixFailure
open Test262 Test262.NumberRadix Test262.NumberRadix.Poison
open DataViewPrimitive (Log ResultHeap symbol noGetter constructorKey ops)
open Flow.Linear (Code machine isolate)
open AsyncMachine (Ends)

abbrev Expression := Flow.ObjectEffect.Code Log Empty Empty Objects.Value
abbrev Tail := Values.Number → Objects.Value → Expression
variable {h t : ResultHeap} {q : Request} {call : RadixCall.Observer} {k : Tail}

def loadReceiver (call : RadixCall.Observer) (x : Target) :
    Code RadixCall.Store Values.Number :=
  (RadixCall.lookup call x).bind fun
    | .normal (.object id) => Flow.Linear.insist (decide (id = methodId))
      ((RadixCall.payload x).bind fun
        | .number n => .done n
        | _ => .blocked "expected a Number receiver")
    | _ => .blocked "missing Number.prototype.toString"

theorem loaded (call : RadixCall.Observer) (x : Target) :
    Ends (loadReceiver call x) x.heap x.number x.heap := by
  refine AsyncMachine.bind.mpr ⟨_,_,RadixCall.found call x,?_⟩
  exact AsyncMachine.checked.mpr ⟨rfl,AsyncMachine.bind.mpr
    ⟨_,_,RadixCall.brand x,AsyncMachine.relation.mpr (Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩)⟩⟩

def primitive : Expression :=
  Flow.Coercion.run (Flow.Coercion.methods (ops hooks)) symbol (some .number) (.object 0)

theorem converts (ready : Ready h) :
    Ends primitive h (.throwValue (.object h.nodes.length)) (after h) :=
  AsyncMachine.relation.mpr
    ((Flow.Coercion.run_iff (Flow.Coercion.models machine (ops hooks)) symbol (some .number) (.object 0)).mpr
      (Objects.Conversion.Exotic.run_iff.mpr (converted ready)))

def argument (call : RadixCall.Observer) (x : Target) (k : Tail) : Expression :=
  (isolate x.heap (loadReceiver call x)).bind fun (n,_) =>
    Flow.ObjectEffect.next primitive (k n)

theorem skips (ready : Ready h) (call : RadixCall.Observer) (x : Target) (k : Tail) :
    Ends (argument call x k) h (.throwValue (.object h.nodes.length)) (after h) := by
  refine AsyncMachine.bind.mpr ⟨(x.number,x.heap),h,
    Flow.Linear.isolate_trace.mpr ⟨loaded call x,rfl⟩,?_⟩
  exact AsyncMachine.bind.mpr ⟨_,_,converts ready,
    AsyncMachine.relation.mpr (Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩)⟩

def fire : Flow.OrdinaryAccess.Dispatcher Log Empty Empty :=
  fun f r args => Flow.Linear.emit (noGetter f r args)

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire noGetter := by
  intro _ _ _ _ _ _
  rw [Flow.Linear.runs_iff]
  rfl

def constructor (id : Objects.ObjectId) : Expression :=
  Flow.OrdinaryAccess.get fire id constructorKey (.object id) 2

theorem catches (ready : Ready h) :
    Ends (constructor h.nodes.length) (after h) (.normal (.object Poison.error.ctor)) (after h) :=
  AsyncMachine.relation.mpr
    ((Flow.OrdinaryAccess.get_iff dispatch _ _ _ _).mpr (Objects.get_iff.mp (caught ready)))

def compare (q : Request) : Objects.Completion Objects.Value → Code ResultHeap Unit
  | .normal (.object id) =>
    Flow.Linear.insist (decide (id = Poison.error.ctor ∧ q.expected = .harness)) (.done ())
  | _ => .blocked "missing error constructor"

def handler (q : Request) : Objects.Completion Objects.Value → Code ResultHeap Unit
  | .throwValue (.object id) => (constructor id).bind (compare q)
  | _ => .blocked "expected an exception object"

def statement (call : RadixCall.Observer) (k : Tail) (q : Request) : Code ResultHeap Unit :=
  (argument call q.target k).bind (handler q)

theorem compared :
    Ends (compare q (.normal (.object Poison.error.ctor))) (after h) () t ↔
      q.expected = .harness ∧ after h = t := by
  rw [compare,AsyncMachine.checked,decide_eq_true_eq,and_iff_right rfl,
    AsyncMachine.relation,Flow.Runs.done_iff,and_iff_right rfl]

theorem statement_iff (ready : Ready h) :
    Ends (statement call k q) h () t ↔ Checked h q ∧ after h = t := by
  constructor
  · intro run
    obtain ⟨v,u,invoke,observe⟩ := AsyncMachine.bind.mp run
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (skips ready call q.target k) invoke
    obtain ⟨d,w,read,check⟩ := AsyncMachine.bind.mp observe
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (catches ready) read
    obtain ⟨expected,eq⟩ := compared.mp check
    exact ⟨⟨resolves _,receiver _,abrupt ready _,(effects h).1,caught ready,expected⟩,eq⟩
  · rintro ⟨ok,rfl⟩
    exact AsyncMachine.bind.mpr ⟨_,_,skips ready call q.target k,
      AsyncMachine.bind.mpr ⟨_,_,catches ready,compared.mpr ⟨ok.expected,rfl⟩⟩⟩

end JsProof.JSCert.Registered.RadixFailure
