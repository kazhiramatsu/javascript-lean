import FlowDataViewBytesCapture
import Test262DataViewByteRules

/-!
Calls capture the reply only after transfer. Assertions instead inspect
the post-transfer scope. Each successful observation establishes bounds
in the actual resulting world, including the world after capture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


def statement : DataViewBytes.Action → Code World (Option Event)
  | .bind name init fresh =>
    (inside (DataViewFlow.bindVar name init fresh)).bind fun _ => .done none
  | .factory name hook ret =>
    (register name hook ret).bind fun _ => .done none
  | .invoke call sink => (sample (.apply call)).bind fun event =>
    (inside (capturePlan sink event)).bind fun _ => .done (some event)
  | .test source expected => (sample source).bind fun event =>
    .read fun t => insist (event.accepts t.scope expected) (.done (some event))

theorem statement_eq (act : DataViewBytes.Action) (h : World) :
    effect (statement act) h = step h act := by
  cases act with
  | bind name init fresh =>
    rw [statement,resume,store_inside,DataViewFlow.bind_eq,step]
    cases h.scope.bind name init fresh <;> rfl
  | factory name hook ret =>
    rw [statement,resume,registered,step]
    cases factory h.scope name hook ret with
    | none => rfl
    | some pair => cases pair; rfl
  | invoke call sink =>
    rw [statement,Flow.Linear.sequence,sample_eq,step]
    apply continue_eq
    rintro ⟨event,t⟩
    dsimp only
    rw [resume,store_inside,capture_eq]
    cases capture t.scope sink event <;> rfl
  | test source expected =>
    rw [statement,Flow.Linear.sequence,sample_eq,step]
    apply continue_eq
    rintro ⟨event,t⟩
    rw [effect,Flow.Linear.test]
    rfl

theorem statement_iff :
    Trace (statement act) h out t ↔ Step h act out t := by
  rw [Trace,trace_iff,statement_eq,step_iff]

theorem observed (ran : Trace (statement act) h (some event) t) :
    t.writes = event.commit h.writes ∧ event.Valid t.scope h.writes := by
  cases statement_iff.mp ran with
  | test seen _ => exact seen.effects
  | invoke seen saved =>
    obtain ⟨same,valid⟩ := seen.effects
    refine ⟨same,?_⟩
    have live := capture_live saved
    cases event with
    | read a v | wrote a v =>
      obtain ⟨⟨n,present,limit⟩,rest⟩ := valid
      exact ⟨⟨n,(live _).trans present,limit⟩,rest⟩
    | _ => trivial

end JsProof.Test262.DataViewBytesComposition
