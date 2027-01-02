import FlowClassRegExpPartsRow

/-! Install any local object in the realm containing the actual assertion
    helpers. Carry its conversion registry unchanged across all calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpParts.PartsFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpItems.ItemFlow (existsAt exists_effect present goals goals_iff)
open RegExpProtocol (Slot Instance)
open StringCast (Frame Registry Fields)
open Values (Text)

open StringCast.CastFlow (heap loadPlan loadPlan_iff)
open RegExpProtocol.ProtocolFlow (beginPlan)

abbrev boot : Frame := ⟨RegExpItems.initial,[]⟩

theorem begin_iff {fs slot x} : Runs machine (beginPlan fs) boot slot x ↔ Began fs slot x := by
  constructor
  · intro run
    cases fs with
    | none => cases run; exact .empty
    | some fs =>
      obtain ⟨v,t,init,done⟩ := Runs.bind_iff.mp run
      cases done
      exact .localObject (loadPlan_iff.mp init)
  intro begun
  cases begun with
  | empty => exact .done
  | localObject init => exact Runs.bind_iff.mpr ⟨_,_,loadPlan_iff.mpr init,.done⟩


def program (p : Program) : Flow.Linear.Code Frame Unit :=
  (beginPlan p.fields).bind fun slot => .read fun x =>
    heap.embed (Flow.Series.compile (row slot x.methods) p.rows)

def Complete (p : Program) := ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) boot) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨slot,x,first,next⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨h,ran,_⟩ := heap.frame.mp (Runs.read_iff.mp next)
    exact ⟨slot,x,h,begin_iff.mp first,rows_iff.mp ran⟩
  rintro ⟨slot,x,t,entry,all⟩
  exact ⟨⟨t,x.methods⟩,Flow.VM.execution_iff.mpr (.bind (begin_iff.mpr entry)
    (.read (heap.frame.mpr ⟨t,rows_iff.mpr all,rfl⟩)))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpParts.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpParts.PartsFlow
