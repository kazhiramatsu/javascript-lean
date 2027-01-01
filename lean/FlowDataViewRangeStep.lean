import FlowDataViewRangeCut

/-!
Assertions use the post-call scope, including any newly allocated
exception identity. Declaring a binding, updating it and detaching
modify that same scope without reporting an assertion result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewRangeComposition
open Objects Objects.DataViews Flow.Linear DataViewRange
open DataViewFlow (Trace scriptPlan)
open TypedArrayBrands (V)
variable {h t u : State} {s : Statement} {event : Event} {out : Option Event}
  {xs ys p : DataViewRange.Program} {es : List Event} {strict host : Bool}
  {probe : Probe} {ref : BufferRef} {obj : ObjectId}


def statement : Statement → Code State (Option Event)
  | .bind name expr => (DataViewFlow.bindVar name expr true).bind fun _ => .done none
  | .assign name expr => (DataViewFlow.bindVar name expr false).bind fun _ => .done none
  | .detach ref => (cut ref).bind fun _ => .done none
  | .observe probe expected => (observePlan probe).bind fun result =>
      .read fun t => insist (expected.accepts t result) (.done (some result))

theorem statement_eq (s : Statement) (h : State) :
    effect (statement s) h = step h s := by
  cases s with
  | bind name expr | assign name expr =>
    rw [statement,resume,DataViewFlow.bind_eq,step]
    apply continue_eq
    intro
    rfl
  | detach ref =>
    rw [statement,Flow.Linear.sequence,cut_eq,step]
    cases h.buffer ref with
    | none => rfl
    | some id =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases h.detach id <;> rfl
  | observe probe expected =>
    rw [statement,Flow.Linear.sequence,observe_eq,step]
    apply continue_eq
    rintro ⟨event,t⟩
    rw [effect,Flow.Linear.test]
    rfl

theorem statement_iff :
    Trace (statement s) h out t ↔ Step h s out t := by
  rw [Trace,trace_iff,statement_eq,step_iff]

theorem detached (exec : Trace (statement (.detach ref)) h out t) :
    ∃ obj, out = none ∧ Trace (cut ref) h obj t ∧ DataViewDetach.Detached h t ref obj := by
  cases statement_iff.mp exec with
  | detach found removed =>
    have ran := cut_iff.mpr ⟨found,removed⟩
    exact ⟨_,rfl,ran,preserves ran⟩

end JsProof.Test262.DataViewRangeComposition
