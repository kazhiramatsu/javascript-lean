import FlowTypedSequenceIteration

/-! The typed-array machine exposes three profile-specific effects.
The default port handles abstract operations one by one. A refined
implementation can substitute a multi-step plan at each of these sites. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedSequence
open Linear (Code effect machine emit fetch sequence)
open Objects (ObjectId Key Heap)
open Objects.TypedArrays.Static (Context Frame End Phase Ops Operation Action)
open Objects.TypedArrays
open Objects.Assignment.Closing (Hooks)
open Objects.Iteration (Record Move)
open Test262.TypedIntrinsic (read read_iff dispatch dispatches)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {hooks : Hooks S}
  {ctx : Context} {p q : Frame} {out : End S} {i : ObjectId} {fuel : Nat}

structure Port (S : Type) where
  length : ObjectId → Code (Heap S) (Objects.Completion Nat)
  construct : ObjectId → List Objects.Value → Code (Heap S) (Objects.Completion Objects.Value)
  put : ObjectId → Nat → Objects.Value → Code (Heap S) (Objects.Completion Unit)

structure Models (port : Port S) (ops : Ops S) : Prop where
  length : ∀ i h, effect (port.length i) h = ops.length h i
  construct : ∀ i xs h, effect (port.construct i xs) h = ops.construct h i xs
  put : ∀ i k v h, effect (port.put i k v) h = ops.put h i k v

def standard (ops : Ops S) : Port S where
  length i := .action (fun h => ops.length h i) "unsupported source length"
  construct i xs := .action (fun h => ops.construct h i xs) "unsupported constructor"
  put i k v := .action (fun h => ops.put h i k v) "unsupported indexed assignment"

theorem standard_models (ops : Ops S) : Models (standard ops) ops := by
  constructor <;> intros <;> exact Linear.action _ _ _

variable {port : Port S}

def invoke (port : Port S) (ops : Ops S) : {A : Type} →
    Operation A → Code (Heap S) (Objects.Completion A)
  | _,.get i k => get ops.hooks i k
  | _,.call fn self xs => emit fun h => Static.call ops h self xs fn
  | _,.capture i => capture ops.hooks i
  | _,.length i => port.length i
  | _,.construct i xs => port.construct i xs
  | _,.put i k v => port.put i k v

theorem invoke_effect (ok : Models port ops) (op : Operation A) (h : Heap S) :
    effect (invoke port ops op) h = Static.invoke ops h op := by
  cases op with
  | get i k => exact get_effect ops.hooks i k h
  | call fn self xs => exact Linear.emit_effect (fun t => Static.call ops t self xs fn) h
  | capture i => exact capture_effect ops.hooks i h
  | length i => exact ok.length i h
  | construct i xs => exact ok.construct i xs h
  | put i k v => exact ok.put i k v h

theorem invoke_iff (ok : Models port ops) {op : Operation A} {status : Objects.Completion A} :
    Runs machine (invoke port ops op) h status t ↔ Static.Invoked ops h op (status,t) := by
  rw [Linear.runs_iff,invoke_effect ok,Static.invoke_iff]

def perform (port : Port S) (ops : Ops S) : Action → Code (Heap S) Frame
  | .blocked => .blocked "unsupported input"
  | .jump q => .done q
  | .perform op site k =>
    (invoke port ops op).bind fun status => .done (Static.resume site k status)
  | .step r k => (advance ops.hooks r).bind fun movement => .done (k movement)

theorem perform_effect (ok : Models port ops) (a : Action) (h : Heap S) :
    effect (perform port ops a) h = Static.perform ops h a := by
  cases a with
  | blocked | jump => rfl
  | perform op site k =>
    rw [perform,sequence,invoke_effect ok,Static.perform]
    cases Static.invoke ops h op <;> rfl
  | step r k =>
    rw [perform,sequence,advance_effect,Static.perform]
    cases Objects.Iteration.step ops.hooks true r h <;> rfl

def tick (port : Port S) (ctx : Context) (ops : Ops S) (p : Frame) : Code (Heap S) Frame :=
  .read fun h => perform port ops (Static.action ctx ops h p)

theorem tick_effect (ok : Models port ops) (ctx : Context) (p : Frame) (h : Heap S) :
    effect (tick port ctx ops p) h = Static.tick ctx ops h p :=
  perform_effect ok (Static.action ctx ops h p) h

theorem tick_iff (ok : Models port ops) :
    VM.Trace Linear.expansion (VM.start (tick port ctx ops p) h) (VM.start (.done q) t) ↔
      Static.Step ctx ops h p t q := by
  rw [Linear.trace_iff,tick_effect ok,Static.tick_iff]

end JsProof.Flow.TypedSequence
