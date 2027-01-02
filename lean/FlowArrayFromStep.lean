import FlowArrayFromPort
import FlowKeyedConstructionClose

/-! IteratorClose shares its lookup, call and error precedence with
collection construction. The continuation always sees the actual
heap left by that close, including a failed return method. -/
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

variable {port : Port S}

def perform (port : Port S) (ops : Ops S) : Action → Code (Heap S) Frame
  | .blocked => .blocked "unsupported input"
  | .jump q => .done q
  | .perform op yes no =>
    (invoke port ops op).bind fun status => .done (ArrayFrom.resume yes no status)
  | .pull r go => (TypedSequence.advance ops.hooks r).bind fun movement => .done (go movement)
  | .close i site err =>
    (Test262.KeyedConstruction.close ops.hooks i err).bind fun exit => .done (.stop site exit)

theorem perform_effect (ok : Models port ops) (a : Action) (h : Heap S) :
    effect (perform port ops a) h = ArrayFrom.perform ops h a := by
  cases a with
  | blocked | jump => rfl
  | perform op yes no =>
    rw [perform,sequence,invoke_effect ok,ArrayFrom.perform]
    cases ArrayFrom.invoke ops h op <;> rfl
  | pull r go =>
    rw [perform,sequence,TypedSequence.advance_effect,ArrayFrom.perform]
    cases step ops.hooks true r h <;> rfl
  | close i site err =>
    rw [perform,sequence,Test262.KeyedConstruction.close_eq,ArrayFrom.perform]
    cases Objects.Assignment.Closing.close ops.hooks h i err.completion <;> rfl

def tick (port : Port S) (ctx : Context) (ops : Ops S) (p : Frame) : Code (Heap S) Frame :=
  .read fun h => perform port ops (ArrayFrom.action ctx ops h p)

theorem tick_effect (ok : Models port ops) (ctx : Context) (p : Frame) (h : Heap S) :
    effect (tick port ctx ops p) h = ArrayFrom.tick ctx ops h p :=
  perform_effect ok (ArrayFrom.action ctx ops h p) h

theorem tick_iff (ok : Models port ops) :
    VM.Trace Linear.expansion (VM.start (tick port ctx ops p) h) (VM.start (.done q) t) ↔
      ArrayFrom.Step ctx ops h p t q := by
  rw [Linear.trace_iff,tick_effect ok,ArrayFrom.tick_iff]

end JsProof.Flow.FromPlan
