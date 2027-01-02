import FlowClassWordCompare
import FlowClassRegExpAccess
import FlowLinearIsolate
import Test262RegExpWordFallback

/-! At helper boundaries only the current exec and symbol supply survive. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.BindingFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine isolate expectTrue Confirms)
open RegExpActions.AdvanceFlow (read read_iff)
open RegExpMatch.AccessFlow (load reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires primitive primitive_effect)
open PrimitiveHome (key)
variable {h t : World} {b d : Binding} {a : Argument}

def project (b : Binding) : Code Unit :=
  (read StringFlags.prototype exec b.handler).bind fun _ =>
  .read fun h => expectTrue (decide (h.extra.issued = b.issued))

theorem project_iff : Runs machine (project b) h () t ↔ Projects b h ∧ t = h := by
  rw [project,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,seen,supply⟩
    obtain ⟨hit,rfl⟩ := read_iff.mp seen
    cases supply with
    | read run =>
      obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp run
      exact ⟨⟨hit,of_decide_eq_true ok⟩,rfl⟩
  rintro ⟨⟨seen,supply⟩,rfl⟩
  exact ⟨_,_,read_iff.mpr ⟨seen,rfl⟩,
    .read ((Confirms.test ..).run.mpr ⟨decide_eq_true supply,rfl⟩)⟩

end JsProof.Test262.RegExpWord.BindingFlow
