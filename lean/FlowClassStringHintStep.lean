import FlowClassStringHintCall

/-! Retain the active method table and every heap change when the result is checked. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint.HintFlow
open Objects
open Flow.Linear (effect machine insist expectTrue Confirms fetch)
open StringScripts (World State)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCreation (boxes)

open StringCoercion.ScopeFlow (heap declaration declaration_iff)

def row : Action → Flow.Linear.Code Frame Unit
  | .declare name fields => declaration (.literal name fields)
  | .compare a e =>
    .read fun f =>
    (heap.embed (call f a)).bind fun c => expectTrue (select e c)

theorem row_iff {f a t} : Flow.Runs machine (row a) f () t ↔ Step f a t := by
  cases a with
  | declare name fields =>
    rw [row,declaration_iff]
    constructor
    · exact Step.declare
    intro decl
    cases decl with
    | declare hit => exact hit
  | compare x e =>
    rw [row,Flow.Runs.read_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨c,_,ran,guard⟩
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp guard
      obtain ⟨u,callHit,rfl⟩ := heap.frame.mp ran
      obtain ⟨_,_,_,arg,step⟩ := converted callHit
      exact .compare (evaluate_iff.mp arg) step (call_iff.mp callHit) (selected yes)
    intro ok
    cases ok with
    | compare _ _ applied seen =>
      exact ⟨_,_,heap.frame.mpr ⟨_,call_iff.mpr applied,rfl⟩,
        (Confirms.test ..).run.mpr ⟨selected_iff.mpr seen,rfl⟩⟩

end JsProof.Test262.StringHint.HintFlow
