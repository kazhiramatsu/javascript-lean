import FlowClassStringCallbackRun

/-! Allocate each function before proceeding to the next declaration and
    preserve function identities in source order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCallback.CallFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open Values (Text)
open Strings.Replacement (Mode)
variable {h t : World}
variable {port : Port} {body : Callback}

def declarePlan : Definitions → Code Environment
  | [] => .done []
  | (name,b) :: rest => (allocate {}).bind fun i =>
    (declarePlan rest).bind fun env => .done ((name,i,b)::env)

theorem declare_effect (defs h) : effect (declarePlan defs) h = some (declare defs h) := by
  induction defs generalizing h with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨k,b⟩ := pair
    rw [declarePlan,Flow.Linear.sequence,declare]
    change (effect ((declarePlan rest).bind _) (h.allocate {}).2) = _
    rw [Flow.Linear.sequence,ih]
    dsimp only [Heap.allocate]
    cases declare rest {h with nodes := h.nodes ++ [{}]}
    rfl

theorem declared_iff {defs env} : declare defs h = (env,t) ↔ Declared defs h env t := by
  refine ⟨declared,?_⟩
  intro ready
  induction ready with
  | empty => rfl
  | allocate made _ _ _ ih =>
    rw [declare,made]
    dsimp only
    rw [ih]

theorem declare_iff {defs env} : Runs machine (declarePlan defs) h env t ↔ Declared defs h env t := by
  rw [Flow.Linear.runs_iff,declare_effect,Option.some.injEq,declared_iff]

end JsProof.Test262.StringCallback.CallFlow
