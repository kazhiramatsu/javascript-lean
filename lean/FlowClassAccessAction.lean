import FlowClassAccessFrame
import FlowClassAccessPick
import FlowRun
import Test262ComputedAccessAction

/-! The same accessor call both selects the precise receiver and
    leaves the observable call history in the result heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedAccess.AccessFlow
open Objects (ObjectId Key Found Descriptor)
open ComputedOrder (Atom)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess

variable {f : Layout} {h t : Store}

def runAction (f : Layout) : Operation → Command Unit
  | .get name expected =>
    (receive f).bind fun self =>
    (fetch (key name)).bind fun k =>
    (pick f self k false (.read expected)).bind fun id =>
    (fire id (.object self) []).bind fun actual =>
      require (actual = .normal (value expected)) (.done ())
  | .set name rhs =>
    (receive f).bind fun self =>
    (fetch (key name)).bind fun k =>
    (pick f self k true .touch).bind fun id =>
    .read fun s =>
      require (s.extra.count < 9007199254740991)
        ((fire id (.object self) [value rhs]).bind fun
          | .normal _ => .done ()
          | _ => .blocked "abrupt setter")
  | .count n => .read fun s => require (s.extra.count = n) (.done ())

theorem projects {op} (ran : Runs machine (runAction f op) h () t) : Step f h op t := by
  cases op with
  | get name expected =>
    obtain ⟨_,_,start,more⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,converted,more⟩ := Runs.bind_iff.mp more
    obtain ⟨keyEq,rfl⟩ := fetched.mp converted
    obtain ⟨_,_,selected,more⟩ := Runs.bind_iff.mp more
    obtain ⟨found,rfl⟩ := pick_iff.mp selected
    obtain ⟨_,_,called,last⟩ := Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := (read_call found).deterministic called
    obtain ⟨_,last⟩ := required.mp last
    cases last
    exact .get (receive_iff.mp start) keyEq found
  | set name rhs =>
    obtain ⟨_,_,start,more⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,converted,more⟩ := Runs.bind_iff.mp more
    obtain ⟨keyEq,rfl⟩ := fetched.mp converted
    obtain ⟨_,_,selected,more⟩ := Runs.bind_iff.mp more
    obtain ⟨found,rfl⟩ := pick_iff.mp selected
    obtain ⟨bound,more⟩ := required.mp (Runs.read_iff.mp more)
    obtain ⟨_,_,called,last⟩ := Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := (write_call found (value rhs)).deterministic called
    cases last
    exact .set (receive_iff.mp start) keyEq found bound
  | count n =>
    obtain ⟨ok,last⟩ := required.mp (Runs.read_iff.mp ran)
    cases last
    exact .count ok

theorem action_iff {op} : Runs machine (runAction f op) h () t ↔ Step f h op t := by
  refine ⟨projects,fun step => ?_⟩
  cases step with
  | get start converted found =>
    exact Runs.bind_iff.mpr ⟨_,_,receive_iff.mpr start,Runs.bind_iff.mpr
      ⟨_,_,fetched.mpr ⟨converted,rfl⟩,Runs.bind_iff.mpr
        ⟨_,_,pick_iff.mpr ⟨found,rfl⟩,Runs.bind_iff.mpr
          ⟨_,_,read_call found,required.mpr ⟨rfl,.done ..⟩⟩⟩⟩⟩
  | set start converted found bound =>
    exact Runs.bind_iff.mpr ⟨_,_,receive_iff.mpr start,Runs.bind_iff.mpr
      ⟨_,_,fetched.mpr ⟨converted,rfl⟩,Runs.bind_iff.mpr
        ⟨_,_,pick_iff.mpr ⟨found,rfl⟩,.read (required.mpr
          ⟨bound,Runs.bind_iff.mpr ⟨_,_,write_call found _,.done ..⟩⟩)⟩⟩⟩
  | count ok => exact .read (required.mpr ⟨ok,.done ..⟩)

end JsProof.Test262.ComputedAccess.AccessFlow
