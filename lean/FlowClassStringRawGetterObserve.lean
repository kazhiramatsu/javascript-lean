import FlowClassStringRawGetterFire
import FlowClassStringRawGetterInstall

/-! The observer consumes the exception from the selected accessor. Its result is also the result of the entire ordinary String.raw plan, so another throw from an earlier operation cannot stand in for it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto user raiseError)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringRaw.RawFlow (methods models resolve resolve_iff)
open StringCodes.CodesFlow (reference reference_iff)
open StringRawAssign.AssignFlow (location location_iff)
open StringRegExp.DescriptorFlow (attributesPlan attributes_effect defineAt define_iff installed_iff)
open PrimitiveHome (key)
open Values (Text)

def errorAt (u : World) : Objects.Completion Text := .throwValue (.object u.nodes.length)
def afterError (u : World) := (u.allocate (proto 6)).2

theorem call_fires {w h root name u i fn s old}
    (selected : StringRaw.Selected w h)
    (base : h.extra.read name = some (.object root))
    (hit : Trigger h root i fn s old u) :
    StringRaw.Invoked w (invocation name) (errorAt u,afterError u) := by
  obtain ⟨work,exec,room⟩ := (Flow.RawSchedule.executed models).mp (raw_throws hit)
  refine ⟨h,.object root,h,[],h,work,selected,.direct ?_,.nil,exec,room⟩
  change (do return (← h.extra.read name,h)) = some (.object root,h)
  rw [base]
  rfl

theorem observed_iff {w h root name u i fn s old want}
    (selected : StringRaw.Selected w h)
    (base : h.extra.read name = some (.object root))
    (hit : Trigger h root i fn s old u) :
    StringRaw.Observed w (invocation name) want (afterError u) ↔
      StringCodes.Observed (afterError u) (StringRaw.result (errorAt u)) want := by
  have expectedCall := call_fires selected base hit
  constructor
  · rintro ⟨out,other,checked⟩
    have a := Flow.Linear.runs_iff.mp (StringRaw.RawFlow.call_iff.mpr expectedCall)
    have b := Flow.Linear.runs_iff.mp (StringRaw.RawFlow.call_iff.mpr other)
    have same : out = errorAt u := congrArg Prod.fst (Option.some.inj (b.symm.trans a))
    rw [same] at checked
    exact checked
  exact fun observed => ⟨_,expectedCall,observed⟩

def assertion (name : String) (r : Ready) (s : Slot) (want : StringCodes.Expected) : Code Unit :=
  resolve.bind fun _ => (location name).bind fun root =>
  (checked root r.owner r.fn s r.prior).bind fun
  | .throwValue value => StringCodes.CodesFlow.inspect (.thrown value) want
  | _ => .blocked "the requested getter did not throw"

theorem assertion_iff {name r s want t} :
    Runs machine (assertion name r s want) r.heap () t ↔ Inspected r name s want t := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨_,h,found,body⟩
    obtain ⟨root,_,base,later⟩ := Runs.bind_iff.mp body
    obtain ⟨read,rfl⟩ := location_iff.mp base
    obtain ⟨reply,_,before,seen⟩ := Runs.bind_iff.mp later
    obtain ⟨u,hit,actual⟩ := trigger_iff.mp before
    cases actual
    obtain ⟨observed,rfl⟩ := StringCodes.CodesFlow.inspect_iff.mp seen
    have selected := resolve_iff.mp found
    exact ⟨_,root,u,selected,read,hit,rfl,(observed_iff selected read hit).mpr observed⟩
  rintro ⟨h,root,u,selected,read,hit,rfl,seen⟩
  have accepted := (observed_iff selected read hit).mp seen
  exact ⟨_,_,resolve_iff.mpr selected,
    Runs.bind_iff.mpr ⟨_,_,location_iff.mpr ⟨read,rfl⟩,Runs.bind_iff.mpr
      ⟨(raiseError u).1,_,trigger_iff.mpr ⟨u,hit,rfl⟩,
        StringCodes.CodesFlow.inspect_iff.mpr ⟨accepted,rfl⟩⟩⟩⟩

end JsProof.Test262.StringRawGetter.GetterFlow
