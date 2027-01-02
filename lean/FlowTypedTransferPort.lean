import FlowTypedArrayMember
import FlowClassLinearFallback
import ObjectTypedTransferLaws

/-! Operation boundary for %TypedArray%.prototype.set. Ordinary
sources go through property lookup and scalar stores. Typed sources
use the dedicated view copy operation. Dispatch is selected from the
current heap after evaluating the offset. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedTransfer
open Linear (Code effect machine emit fetch sequence)
open Objects (ObjectId Key Heap)
open Objects.TypedArrays.Transfer (Context Frame End Phase Status Ops Operation Action)
open Objects.TypedArrays
open Test262.TypedIntrinsic (read read_iff dispatch dispatches)
variable {S A : Type} {h t : Heap S} {ops : Ops S}
  {ctx : Context} {p q : Frame} {out : End S} {i : ObjectId} {fuel : Nat}

structure Port (S : Type) where
  fire : OrdinaryAccess.Dispatcher S Empty Empty
  number : Objects.Value → Code (Heap S) (Objects.Completion Values.Number)
  box : Objects.Value → Code (Heap S) (Objects.Completion ObjectId)
  put : ObjectId → Nat → Objects.Value → Code (Heap S) (Objects.Completion Unit)
  copy : ObjectId → Nat → ObjectId → Nat → Code (Heap S) (Objects.Completion Unit)

structure Models (port : Port S) (ops : Ops S) : Prop where
  fire : OrdinaryAccess.Dispatches machine port.fire ops.calls
  number : ∀ v h, effect (port.number v) h = ops.toNumber h v
  box : ∀ v h, effect (port.box v) h = ops.box h v
  put : ∀ id k v h, effect (port.put id k v) h = ops.put h id k v
  copy : ∀ dst off src n h, effect (port.copy dst off src n) h = ops.copy h dst off src n

def standard (ops : Ops S) : Port S where
  fire := dispatch ops.calls
  number v := .action (fun h => ops.toNumber h v) "unsupported number conversion"
  box v := .action (fun h => ops.box h v) "unsupported source boxing"
  put id k v := .action (fun h => ops.put h id k v) "unsupported element store"
  copy dst off src n := .action (fun h => ops.copy h dst off src n) "unsupported view copy"

theorem standard_models (ops : Ops S) : Models (standard ops) ops :=
  ⟨dispatches ops.calls,fun _ _ => Linear.action _ _ _,fun _ _ => Linear.action _ _ _,
    fun _ _ _ _ => Linear.action _ _ _,fun _ _ _ _ _ => Linear.action _ _ _⟩

variable {port : Port S}

def invoke (port : Port S) : {α : Type} → Operation α → Code (Heap S) (Objects.Completion α)
  | _,.number v => port.number v
  | _,.box v => port.box v
  | _,.get id key => .read fun h =>
    OrdinaryAccess.get port.fire id key (.object id) h.nodes.length
  | _,.put id k v => port.put id k v
  | _,.copy dst off src n => port.copy dst off src n

theorem invoke_effect (ok : Models port ops) (op : Operation A) (h : Heap S) :
    effect (invoke port op) h = Transfer.invoke ops h op := by
  cases op with
  | number v => exact ok.number v h
  | box v => exact ok.box v h
  | get id key =>
    exact Linear.effect_of_implements
      (OrdinaryAccess.get_iff ok.fire id key (.object id) h.nodes.length) h
  | put id k v => exact ok.put id k v h
  | copy dst off src n => exact ok.copy dst off src n h

theorem invoke_iff (ok : Models port ops) {op : Operation A} {rc : Objects.Completion A} :
    Runs machine (invoke port op) h rc t ↔ Transfer.Invoked ops h op (rc,t) := by
  rw [Linear.runs_iff,invoke_effect ok,Transfer.invoke_iff]

def perform (port : Port S) : Action → Code (Heap S) Frame
  | .blocked => .blocked "unsupported transfer"
  | .jump q => .done q
  | .perform op site k => (invoke port op).bind fun status => .done (Transfer.resume site k status)

theorem perform_effect (ok : Models port ops) (a : Action) (h : Heap S) :
    effect (perform port a) h = Transfer.perform ops h a := by
  cases a with
  | blocked | jump => rfl
  | perform op site k =>
    rw [perform,sequence,invoke_effect ok,Transfer.perform]
    cases Transfer.invoke ops h op <;> rfl

def tick (port : Port S) (ctx : Context) (ops : Ops S) (p : Frame) : Code (Heap S) Frame :=
  .read fun h => perform port (Transfer.action ctx ops h p)

theorem tick_effect (ok : Models port ops) (ctx : Context) (p : Frame) (h : Heap S) :
    effect (tick port ctx ops p) h = Transfer.tick ctx ops h p :=
  perform_effect ok (Transfer.action ctx ops h p) h

theorem tick_iff (ok : Models port ops) :
    VM.Trace Linear.expansion (VM.start (tick port ctx ops p) h) (VM.start (.done q) t) ↔
      Transfer.Step ctx ops h p t q := by
  rw [Linear.trace_iff,tick_effect ok,Transfer.tick_iff]

end JsProof.Flow.TypedTransfer
