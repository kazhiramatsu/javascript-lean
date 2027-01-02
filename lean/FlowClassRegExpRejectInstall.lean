import FlowClassRegExpRejectSetup

/-! Assignment to the constructor differs from assignment to
    its species holder. Borrowing leaves the evaluated operand alone. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchReject.RejectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open RegExpMatch (literalId initial operations Construct)
open RegExpMatch.AccessFlow (path path_effect resolves assign_effect)
open SpeciesConstructor (ctorKey)
open StringScripts (World proto)
open StringScripts.StringFlow (V Code fire fires basic basic_effect allocate)
open StringMatchIterator (species)
variable {g : Gate} {p : Program} {x : Probe} {h t u : World} {v : V}

open StringScripts.StringFlow (primitive primitive_effect)

def putValue (v : V) : Gate → Code Unit
  | .borrowed => .done ()
  | .constructor => RegExpMatch.AccessFlow.assign literalId ctorKey v
  | .species => RegExpMatch.AccessFlow.assign holder species v

theorem put_iff :
    Runs machine (putValue v g) h () t ↔ assign h v g = some t := by
  cases g with
  | borrowed =>
    constructor <;> intro ok <;> cases ok <;> first | exact .done | rfl
  | constructor | species => exact Flow.Linear.Commands.exact_run (assign_effect ..)

theorem placed :
    Runs machine (putValue v g) h () t ↔ Assigned h v g t := by
  rw [put_iff]
  refine ⟨assigned,?_⟩
  intro ok
  cases ok with
  | borrowed => rfl
  | constructor set | species set => exact RegExpMatch.AccessFlow.assigned.mpr set

def prepare (g : Gate) (x : Probe) : Code V :=
  (path g.before).bind fun _ =>
    (primitive x.value).bind fun val =>
      (putValue val g).bind fun _ =>
        (path g.lookup).bind fun _ => .done val

theorem prepare_iff :
    Runs machine (prepare g x) h v t ↔
    RegExpMatch.Resolved h g.before ∧
      (∃ u, StringScripts.atom x.value h = some (v,u) ∧ Assigned u v g t) ∧
      RegExpMatch.Resolved t g.lookup := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,before,rest⟩
    obtain ⟨yes,rfl⟩ := (path_effect ..).run.mp before
    obtain ⟨val,w,init,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,write,look⟩ := Runs.bind_iff.mp more
    obtain ⟨_,_,seen,done⟩ := Runs.bind_iff.mp look
    obtain ⟨lookup,rfl⟩ := (path_effect ..).run.mp seen
    cases done
    exact ⟨resolves.mp yes,⟨w,(primitive_effect ..).symm.trans
      (Flow.Linear.runs_iff.mp init),placed.mp write⟩,resolves.mp lookup⟩
  rintro ⟨before,⟨w,init,write⟩,seen⟩
  exact ⟨(),_,(path_effect ..).run.mpr ⟨resolves.mpr before,rfl⟩,.bind
    (Flow.Linear.runs_iff.mpr ((primitive_effect ..).trans init)) (.bind
      (placed.mpr write) (.bind ((path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩) .done))⟩

end JsProof.Test262.RegExpMatchReject.RejectFlow
