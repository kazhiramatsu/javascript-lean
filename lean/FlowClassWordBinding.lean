import FlowClassWordIssued

/-! Materialize the retained binding, perform the assignment in its heap, and pass the new binding on. -/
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

abbrev Routine := Flow.Linear.Code Binding

def replace (a : Argument) : Routine Unit :=
  .read fun b => (isolate b.realm.heap (install b a)).bind fun pair => .write pair.1 (.done ())

theorem replace_iff : Runs machine (replace a) b () d ↔ Replaced b a d := by
  constructor
  · intro seen
    cases seen with
    | read inner =>
      obtain ⟨⟨cur,heap⟩,_,run,done⟩ := Runs.bind_iff.mp inner
      obtain ⟨installed,rfl⟩ := Flow.Linear.isolate_iff.mp run
      cases done with
      | write last =>
        cases last
        exact (install_iff.mp installed).1
  intro ok
  exact .read (.bind (Flow.Linear.isolate_iff.mpr ⟨installed ok,rfl⟩) (.write .done))

end JsProof.Test262.RegExpWord.BindingFlow
