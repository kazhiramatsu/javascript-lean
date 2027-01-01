import FlowClassArrayAttempt

/-! Each command starts at the last heap. A handler sees the writes
    and allocations made before the failed operation, including reset. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayScripts.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def assign (id : String) (v : V) : Code Unit :=
  emit fun h => ((),declare h id v)

def resetBinding : Option Bool → Code Unit
  | none => .done ()
  | some fresh => .read fun h => insist (fresh || (lookup h "x").isSome) <|
      (base (.literal [])).bind (assign "x")

theorem initialize_effect (setup h) :
    effect (resetBinding setup) h = (reset h setup).map receipt := by
  cases setup with
  | none => rfl
  | some fresh =>
    rw [resetBinding,effect,reset]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (base_effect (.literal []) h)
    intros
    rfl

def compareWith (a b : Expr) (pred : V → V → Bool) : Code Unit :=
  (expression a).bind fun x =>
  (expression b).bind fun y =>
    insist (pred x y) (.done ())

theorem comparison (a b pred h) :
    effect (compareWith a b pred) h = (compare h a b pred).map receipt := by
  rw [compareWith,compare]
  apply Flow.Linear.Gate.value (expression_effect a h)
  intro x t
  apply Flow.Linear.Gate.value (expression_effect b t)
  intro y _
  dsimp only
  cases pred x y <;> rfl

def command : Statement → Code Unit
  | .bind fresh id e => .read fun h =>
    insist (fresh || (lookup h id).isSome) <| (expression e).bind (assign id)
  | .write b k expr => (object b).bind fun i => fetch k.key fun key =>
    (expression expr).bind (SearchScripts.SearchFlow.writeArray i key)
  | .same neg left right => compareWith left right (same neg)
  | .requireEqual left right _ => compareWith left right strict
  | .throws op => rejected op
  | .caught setup op _ expected =>
    insist expected <| (resetBinding setup).bind fun _ => rejected op

theorem command_effect (s h) : effect (command s) h = (step h s).map receipt := by
  cases s with
  | bind fresh id e =>
    rw [command,effect,step]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expression_effect e h)
    intros
    rfl
  | write b k e =>
    rw [command,step]
    apply Flow.Linear.Gate.value (object_effect b h)
    intro i h
    apply found
    intro key
    apply Flow.Linear.Gate.value (expression_effect e h)
    intro v t
    exact SearchScripts.SearchFlow.writeArray_effect i key v t
  | same | requireEqual => exact comparison ..
  | throws op => exact rejected_effect op h
  | caught setup op _ _ =>
    rw [command,step]
    apply allow
    intro _
    apply Flow.Linear.Framed.then_heap (initialize_effect setup h)
    intro t
    exact rejected_effect op t

theorem executed {s h t} : Runs machine (command s) h () t ↔ Performs h s t :=
  (Flow.Linear.Commands.exact_run (command_effect s h)).trans (step_iff h s t)

theorem caught {setup op message expected h t} :
    Runs machine (command (.caught setup op message expected)) h () t ↔
      expected = true ∧ ∃ mid, Runs machine (resetBinding setup) h () mid ∧
        Runs machine (rejected op) mid () t := by
  rw [executed]
  constructor
  · rintro ⟨ok,mid,first,last⟩
    exact ⟨ok,mid,(Flow.Linear.Commands.exact_run (initialize_effect setup h)).mpr first,
      failed_iff.mpr last⟩
  · rintro ⟨ok,mid,first,last⟩
    exact ⟨ok,mid,(Flow.Linear.Commands.exact_run (initialize_effect setup h)).mp first,
      failed_iff.mp last⟩

end JsProof.Test262.ArrayScripts.ArrayFlow
