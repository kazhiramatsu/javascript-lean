import FlowBufferAttemptHook
import FlowLinearQuery

/-!
Brand and limit checks precede argument conversion. A missing
transfer length uses the current size. Conversion sees the original
buffer, while the post-conversion checks see the potentially detached
one. An admitted size is a precondition for a later update only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferAttemptComposition
open Values Objects Objects.Buffers Objects.Buffers.Attempt Flow.Linear BufferAttempt
open DataViewFlow (Trace)
variable {op : Operation} {a : Argument} {b : Slots} {c : Case} {result : Report}
  {xs ys : List Case} {p : BufferAttempt.Program} {results : List Report} {strict : Bool}


def classify (op : Operation) (reply : Objects.Completion Number) (s : State) :
    Code Unit Report :=
  match reply with
  | .typeError => .done ⟨.conversion,some s.buffer,s.log⟩
  | .throwValue _ => .blocked "unsupported hook throw"
  | .normal x =>
    match DataViews.toIndex x with
    | .error _ => .done ⟨.index,some s.buffer,s.log⟩
    | .ok n => .done ⟨decideSize op s.buffer n,some s.buffer,s.log⟩

def converted (op : Operation) (b : Slots) (a : Argument) : Code Unit Report :=
  (isolate (heap a b) (numeric a)).bind fun result =>
    classify op result.1 result.2.extra

theorem converted_eq (op : Operation) (b : Slots) (a : Argument) :
    Query.eval (converted op b a) = do
      let (result,h) ← Attempt.convert b a
      let phase ← match result with
        | .typeError => some Phase.conversion
        | .normal n => some (post op n h.extra.buffer)
        | .throwValue _ => none
      return ⟨phase,some h.extra.buffer,h.extra.log⟩ := by
  rw [converted,Query.bind,Query.run,numeric_eq]
  cases Attempt.convert b a with
  | none => rfl
  | some pair =>
    obtain ⟨reply,h⟩ := pair
    cases reply with
    | typeError | throwValue => rfl
    | normal x =>
      dsimp only [Bind.bind,Option.bind,classify,post]
      cases DataViews.toIndex x <;> rfl

def length (op : Operation) (b : Slots) (a : Argument) : Code Unit Report :=
  match op,a with
  | .move _,.missing => .done ⟨decideSize op b b.size,some b,[]⟩
  | _,_ => converted op b a

theorem length_eq (op : Operation) (b : Slots) (a : Argument) :
    Query.eval (length op b a) = finish op b a := by
  cases op with
  | resize | grow => exact converted_eq ..
  | move m =>
    cases a with
    | missing => rfl
    | _ => exact converted_eq ..

def attemptPlan (op : Operation) (slot : Option Slots) (a : Argument) : Code Unit Report :=
  match slot with
  | none => .done ⟨.slot,none,[]⟩
  | some b =>
    if op.needsLimit && b.limit.isNone then .done ⟨.slot,some b,[]⟩
    else if b.isShared = op.shared then length op b a
    else .done ⟨.shared,some b,[]⟩

theorem attempt_eq (op : Operation) (slot : Option Slots) (a : Argument) :
    Query.eval (attemptPlan op slot a) = attempt op slot a := by
  cases slot with
  | none => rfl
  | some b =>
    rw [attemptPlan,attempt,Operation.gate]
    split
    · rfl
    · split
      · exact length_eq op b a
      · rfl

theorem attempted {slot : Option Slots} :
    Sample.Seen (attemptPlan op slot a) result ↔ Attempted op a slot result := by
  rw [Sample.Seen,Query.trace,attempt_eq,attempted_iff]

theorem skipped {phase : Phase} (bad : op.gate b = some phase) (a : Argument) :
    Sample.Seen (attemptPlan op (some b) a) ⟨phase,some b,[]⟩ ∧ phase.status = .typeError :=
  ⟨attempted.mpr (.refused bad),(no_conversion bad a).2⟩

end JsProof.Test262.BufferAttemptComposition
