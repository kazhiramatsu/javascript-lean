import FlowClassRegExpSharedEngine

/-! Open the script environment once. Each invocation can access the same conversion methods. All subsequent writes target the heap within this environment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpProtocol.ProtocolFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode tick tick_effect fire fires get raise)
open RegExpMatch.AccessFlow (path path_effect resolves)
open RegExpArray.ArrayFlow (create create_effect)
open StringCast (Registry Frame Fields)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open Values (Text)

open StringCast.CastFlow (heap)
abbrev Schedule := Slot → Registry → Code Unit

def command (fields : Option Fields) (rows : Schedule) : Flow.Linear.Code Frame Unit :=
  (beginPlan fields).bind fun slot => .read fun x => heap.embed (rows slot x.methods)

theorem command_iff {fields rows t} :
    Runs machine (command fields rows) boot () t ↔
    ∃ slot x, Began fields slot x ∧ Runs machine (rows slot x.methods) x.heap () t.heap ∧
      t.methods = x.methods := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨slot,x,made,exec⟩
    obtain ⟨u,used,rfl⟩ := heap.frame.mp (Runs.read_iff.mp exec)
    exact ⟨slot,x,begin_iff.mp made,used,rfl⟩
  rintro ⟨slot,x,made,exec,eq⟩
  exact ⟨slot,x,begin_iff.mpr made,Runs.read_iff.mpr (heap.frame.mpr
    ⟨_,exec,show Frame.mk t.heap x.methods = t by rw [← eq]⟩)⟩

def Complete (fields : Option Fields) (rows : Schedule) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (command fields rows) boot) (Flow.VM.start (.done ()) t)

theorem complete_iff {fields rows} :
    Complete fields rows ↔
    ∃ slot x t, Began fields slot x ∧ Runs machine (rows slot x.methods) x.heap () t := by
  constructor
  · rintro ⟨t,exec⟩
    obtain ⟨slot,x,made,used,_⟩ := command_iff.mp (Flow.VM.execution_iff.mp exec)
    exact ⟨slot,x,t.heap,made,used⟩
  rintro ⟨slot,x,t,made,used⟩
  exact ⟨⟨t,x.methods⟩,Flow.VM.execution_iff.mpr (command_iff.mpr ⟨slot,x,made,used,rfl⟩)⟩

end JsProof.Test262.RegExpProtocol.ProtocolFlow
