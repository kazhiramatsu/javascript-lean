import FlowClassStampRead
import FlowClassStampTest
import Test262ClassStamp

/-! Every observation originates in the current state. SameValue consumes
    the evaluated primitive, while the log assertion observes the entire
    sequence of get-trap keys. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

def command (p : Stamp.Program) : Stamp.Cmd → Task Event
  | .emptyObject name => (empty name).bind fun _ => .done .effect
  | .wrap name target => (wrap name target).bind fun _ => .done .effect
  | .make name q => (construct p.decls q).bind fun
    | .normal id => .read fun w => .write (w.maybeBind name id) (.done .effect)
    | _ => .blocked "abrupt constructor"
  | .assign target key v => (assign target key v).bind fun _ => .done .effect
  | .save name q => (normalCall q).bind fun d =>
    .read fun w => .write (w.save name d) (.done .effect)
  | .same expr expected => (read p.setup expr).bind fun d =>
    if Harness.same d expected then .done (.same d) else .blocked "different values"
  | .owns target key => fetch (fun w => ownCheck w.heap target true key) fun
    | true => .done .own
    | false => .blocked "absent property"
  | .catches kind test => (catchAs p.decls kind test).bind fun _ => .done (.caught kind)
  | .log keys => .read fun w =>
    if logMatches w keys then .done (.log w.log) else .blocked "different access log"

theorem command_iff {p : Stamp.Program} {c : Stamp.Cmd} {w t : World} {event : Event} :
    Runs machine (command p c) w event t ↔ Stamp.Passed p w c event t := by
  constructor
  · intro ran
    cases c with
    | emptyObject name =>
      obtain ⟨⟨⟩,_,made,last⟩ := Runs.bind_iff.mp ran
      cases last
      cases empty_iff.mp made
      exact .emptyObject
    | wrap name target =>
      obtain ⟨⟨⟩,_,made,last⟩ := Runs.bind_iff.mp ran
      cases last
      exact .wrap (wrap_iff.mp made)
    | make name q =>
      obtain ⟨status,_,built,last⟩ := Runs.bind_iff.mp ran
      cases status with
      | normal id =>
        rw [Runs.read_iff,Runs.write_iff] at last
        cases last
        exact .make (construct_iff.mp built)
      | _ => cases last
    | assign target key v =>
      obtain ⟨⟨⟩,_,set,last⟩ := Runs.bind_iff.mp ran
      cases last
      exact .assign (assign_iff.mp set)
    | save name q =>
      obtain ⟨_,_,called,last⟩ := Runs.bind_iff.mp ran
      rw [Runs.read_iff,Runs.write_iff] at last
      cases last
      exact .save (normalCall_iff.mp called)
    | same expr expected =>
      obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp ran
      split at last
      · rename_i ok
        cases (Harness.same_iff _ _).mp ok
        cases last
        exact .same ((read_iff _ _).mp first)
      · cases last
    | owns target key =>
      obtain ⟨found,ok,last⟩ := fetch_iff.mp ran
      cases found <;> cases last
      exact .owns ok
    | catches kind test =>
      obtain ⟨⟨⟩,_,inv,last⟩ := Runs.bind_iff.mp ran
      cases last
      obtain ⟨_,attempted,ok⟩ := catchAs_iff.mp inv
      exact .caught attempted ok
    | log keys =>
      rw [command,Runs.read_iff] at ran
      split at ran
      · rename_i ok
        cases ran
        cases (logMatches_iff _ _).mp ok
        exact .log
      · cases ran
  · intro ok
    cases ok with
    | emptyObject => exact Runs.bind_iff.mpr ⟨(),_,empty_iff.mpr rfl,.done⟩
    | wrap built => exact Runs.bind_iff.mpr ⟨(),_,wrap_iff.mpr built,.done⟩
    | make built => exact Runs.bind_iff.mpr ⟨_,_,construct_iff.mpr built,.read (.write .done)⟩
    | assign set => exact Runs.bind_iff.mpr ⟨(),_,assign_iff.mpr set,.done⟩
    | save called =>
      exact Runs.bind_iff.mpr ⟨_,_,normalCall_iff.mpr called,.read (.write .done)⟩
    | same first =>
      refine Runs.bind_iff.mpr ⟨_,_,(read_iff _ _).mpr first,?_⟩
      rw [ite_eq_left ((Harness.same_iff _ _).mpr rfl)]; exact .done
    | owns read => exact fetch_iff.mpr ⟨true,read,.done⟩
    | caught attempted caught =>
      exact Runs.bind_iff.mpr ⟨(),_,catchAs_iff.mpr ⟨_,attempted,caught⟩,.done⟩
    | log =>
      rw [command,Runs.read_iff,ite_eq_left ((logMatches_iff _ _).mpr rfl)]
      exact .done

end JsProof.Test262.Classes.StampFlow
