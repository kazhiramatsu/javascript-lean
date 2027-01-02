import FlowClassStringVisitChild

/-! Methods added after the new expression see the instance as assignment receiver and retain the registry containing inherited methods. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

def inheritFrom (base : ObjectId) : Option Child → Task ObjectId
  | none => .done base
  | some c =>
    (heap.embed (child c base)).bind fun i =>
    (fields .assignment i c.own).bind fun _ => .done i

theorem inherit_iff {base f c i t} : Runs machine (inheritFrom base c) f i t ↔ Extended base f c i t := by
  constructor
  · intro ran
    cases c with
    | none => cases ran; exact .plain
    | some c =>
      obtain ⟨j,_,made,tail⟩ := Runs.bind_iff.mp ran
      obtain ⟨h,build,rfl⟩ := heap.frame.mp made
      obtain ⟨_,_,added,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .derived (child_iff.mp build) (fields_iff.mp added)
  intro ok
  cases ok with
  | plain => exact .done
  | derived made wrote =>
    exact .bind (heap.frame.mpr ⟨_,child_iff.mpr made,rfl⟩)
      (.bind (fields_iff.mpr wrote) .done)

theorem extend_iff {base f c i t} : extend base f c = some (i,t) ↔ Extended base f c i t := by
  refine ⟨extended,?_⟩
  intro ok
  cases ok with
  | plain => rfl
  | derived made wrote =>
    exact Assign.bind_some_iff.mpr ⟨(_, _),construct_iff.mpr made,
      Assign.bind_some_iff.mpr ⟨_,install_iff.mpr wrote,rfl⟩⟩

end JsProof.Test262.StringVisit.VisitFlow
