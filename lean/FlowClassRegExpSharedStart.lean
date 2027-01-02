import FlowClassStringCastInvoke
import FlowClassRegExpArrayFile
import Test262RegExpProtocolRows

/-! A common entry for symbolic methods, with the local object and captured conversion functions passed through the boundary to the script heap. -/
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

abbrev boot : Frame := ⟨initial,[]⟩

def beginPlan : Option Fields → Flow.Linear.Code Frame Slot
  | none => .done none
  | some fs => (loadPlan (.object fs)).bind fun x => .done (some x)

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

def operand (slot : Slot) : Operand → Code V
  | .primitive v => .done (.primitive v)
  | .reference => fetch slot .done
  | .symbol k => (path k.name).bind fun _ => .done (.symbol k.symbol.id)

theorem operand_iff {slot op h v t} :
    Runs machine (operand slot op) h v t ↔ Evaluated h slot op v ∧ t = h := by
  constructor
  · intro run
    cases op with
    | primitive => cases run; exact ⟨.primitive,rfl⟩
    | reference =>
      cases slot with
      | none => cases run
      | some => cases run; exact ⟨.reference rfl,rfl⟩
    | symbol k =>
      obtain ⟨_,u,read,last⟩ := Runs.bind_iff.mp run
      cases last
      obtain ⟨ok,eq⟩ := (path_effect k.name h).run.mp read
      exact ⟨.symbol (resolves.mp ok),eq⟩
  rintro ⟨ready,rfl⟩
  cases ready with
  | primitive => exact .done
  | reference eq => cases eq; exact .done
  | symbol found =>
    exact Runs.bind_iff.mpr ⟨_,_,(path_effect _ _).run.mpr ⟨resolves.mpr found,rfl⟩,.done⟩

end JsProof.Test262.RegExpProtocol.ProtocolFlow
