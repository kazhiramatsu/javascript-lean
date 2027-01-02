import FlowTypedSequenceIteration
import ObjectArrayFromLaws

/-! Reuse the iterator protocol shared with TypedArray.from. Array.from
has a distinct target interface. Every method returns an exact updated
heap, even on a throw. Here the constructor receives an optional size. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}

structure Port (S : Type) where
  length : ObjectId → Code (Heap S) (Objects.Completion Nat)
  construct : Objects.Value → Option Nat → Code (Heap S) (Objects.Completion ObjectId)
  define : ObjectId → Nat → Objects.Value → Code (Heap S) (Objects.Completion Unit)
  finish : ObjectId → Nat → Code (Heap S) (Objects.Completion Unit)

structure Models (port : Port S) (ops : Ops S) : Prop where
  length : ∀ i h, effect (port.length i) h = ops.length h i
  construct : ∀ c size h, effect (port.construct c size) h = ops.construct h c size
  define : ∀ i k v h, effect (port.define i k v) h = ops.define h i k v
  finish : ∀ i k h, effect (port.finish i k) h = ops.finish h i k

def apply (ops : Ops S) (fn self : Objects.Value) (args : List Objects.Value) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  match fn with
  | .object i => .read fun h =>
    if ops.hooks.callable h i then Test262.TypedIntrinsic.dispatch ops.hooks.call i self args
    else .done .typeError
  | _ => .done .typeError

theorem apply_effect (ops : Ops S) (fn self : Objects.Value) (args : List Objects.Value)
    (h : Heap S) :
    effect (apply ops fn self args) h = some (ArrayFrom.call ops h self args fn) := by
  cases fn with
  | object id =>
    rw [apply,effect,ArrayFrom.call]
    cases ops.hooks.callable h id with
    | true => exact Linear.emit_effect _ _
    | false => rfl
  | _ => rfl

def invoke (port : Port S) (ops : Ops S) : {A : Type} →
    Operation A → Code (Heap S) (Objects.Completion A)
  | _,.get i k => TypedSequence.get ops.hooks i k
  | _,.call fn self xs => apply ops fn self xs
  | _,.capture i => TypedSequence.capture ops.hooks i
  | _,.length i => port.length i
  | _,.construct c size => port.construct c size
  | _,.define i k v => port.define i k v
  | _,.finish i k => port.finish i k

variable {port : Port S}

theorem invoke_effect (ok : Models port ops) (op : Operation A) (h : Heap S) :
    effect (invoke port ops op) h = ArrayFrom.invoke ops h op := by
  cases op with
  | get i k => exact TypedSequence.get_effect ops.hooks i k h
  | call fn self xs => exact apply_effect ops fn self xs h
  | capture i => exact TypedSequence.capture_effect ops.hooks i h
  | length i => exact ok.length i h
  | construct c size => exact ok.construct c size h
  | define i k v => exact ok.define i k v h
  | finish i k => exact ok.finish i k h

theorem invoke_iff (ok : Models port ops) {op : Operation A} {status : Objects.Completion A} :
    Runs machine (invoke port ops op) h status t ↔ ArrayFrom.Invoked ops h op (status,t) := by
  rw [Linear.runs_iff,invoke_effect ok,ArrayFrom.invoke_iff]

end JsProof.Flow.FromPlan
