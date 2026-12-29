import ObjectContractExit
import ObjectClosedDefinition

/-!
An ordinary definition can fail after evaluating stateful descriptor
fields. Object.defineProperty and Reflect.defineProperty start from
the same inputs and keep the same converted heap. Only the latter
runs a value continuation on rejection. Cleanup runs on both paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Logic

open Properties
variable {S A B : Type} {hooks : Hooks S} {h t u : Heap S} {i fuel : Nat}
  {k : Key} {attrs : Value}

def defineOn (m : Method) (hooks : Hooks S) (fuel i : Nat) (k : Key) (attrs : Value) :
    Action (Heap S) Value :=
  fun s => defineProperty m hooks s fuel (.object i) k attrs

def ConvertedClosed (hooks : Hooks S) (h : Heap S) (fuel i : Nat) (k : Key) (attrs : Value)
    (t : Heap S) := ∃ d o,
  toDescriptor hooks h fuel attrs = some (.normal d,t) ∧ t.node i = some o ∧
    o.extensible = false ∧ o.own k = none

theorem rejected_contract (ready : ConvertedClosed hooks h fuel i k attrs t)
    (m : Method) : defineOn m hooks fuel i k attrs h = some (m.result i false,t) := by
  obtain ⟨_,_,converted,node,closed,absent⟩ := ready
  exact ClosedDefinition.after converted node closed absent m

theorem rejected_bind (ready : ConvertedClosed hooks h fuel i k attrs t)
    (nextStep : Value → Action (Heap S) A) :
    bind (defineOn .object hooks fuel i k attrs) nextStep h = some (.typeError,t) ∧
    bind (defineOn .reflect hooks fuel i k attrs) nextStep h =
      nextStep (.primitive (.flag false)) t := by
  constructor
  · rw [bind,rejected_contract ready]; rfl
  · rw [bind,rejected_contract ready]; rfl

theorem rejected_cleanup {after : Action (Heap S) B} {c : Completion B}
    (ready : ConvertedClosed hooks h fuel i k attrs t) (finish : after t = some (c,u))
    (m : Method) :
    cleanup (defineOn m hooks fuel i k attrs) after h =
      some (overrideWith (m.result i false) c,u) :=
  cleanup_result (rejected_contract ready m) finish

theorem rejected_handle (ready : ConvertedClosed hooks h fuel i k attrs t)
    (onType : Action (Heap S) Value) (onThrow : Value → Action (Heap S) Value) :
    handle (defineOn .object hooks fuel i k attrs) onType onThrow h = onType t ∧
    handle (defineOn .reflect hooks fuel i k attrs) onType onThrow h =
      some (.normal (.primitive (.flag false)),t) := by
  constructor
  · rw [handle,resume_at (rejected_contract ready .object)]; rfl
  · rw [handle,resume_at (rejected_contract ready .reflect)]; rfl

end JsProof.Objects.Logic
