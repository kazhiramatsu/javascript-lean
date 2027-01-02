import FlowClassRegExpSiteLiteral

/-! Continue on the successful matcher and its exact heap. An abrupt result cannot satisfy a normal-return observation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open RegExpMatchAll (Result)
open StringFlags (Realm)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
variable {A : Type} {s : Site A} {r : Realm} {h t : World}
  {call : Handler A} {eval : Callback A} {v : V}

abbrev Observe (A : Type) := Site A → RegExpMatchAll.Result → Code Unit

def after (s : Site A) (call : Handler A) (eval : Callback A) (v : V) (see : Observe A) :=
  (execute s call eval v).bind fun
  | .normal q => see s q
  | _ => .blocked "expected a RegExp String Iterator"

theorem after_iff (ok : Handles call eval) {see : Observe A} :
    Runs machine (after s call eval v see) s.realm.heap () t ↔
      ∃ q h, s.Executed eval v (.normal q,h) ∧ Runs machine (see s q) h () t := by
  rw [after,Runs.bind_iff]
  constructor
  · rintro ⟨out,h,run,rest⟩
    cases out with
    | normal q => exact ⟨q,h,(execute_iff ok).mp run,rest⟩
    | throwValue | typeError => cases rest
  rintro ⟨q,h,run,rest⟩
  exact ⟨_,_,(execute_iff ok).mpr run,rest⟩

end JsProof.Test262.RegExpMatch.SpeciesFlow
