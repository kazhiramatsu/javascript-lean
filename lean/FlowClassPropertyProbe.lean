import FlowClassPropertyAccess
import FlowMetadataProbe

/-!
The property helper runs in the class heap. It has no language-call
requests. In particular the helper's successful delete remains visible
to the next assertion, and the restore step is not the final state.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PropertyFlow
open Values Objects WithProperties ClassFlow
open Flow (Plan Runs)


def helper : Flow.Component Store Empty Unit Store Dispatch Reply where
  view := id
  put := fun _ h => h
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := Empty.elim
  pack := fun _ => .normal .undef
  unpack := fun _ => some ()
  roundtrip := fun _ => rfl

theorem helper_fits : helper.Fits FunctionMetadataComposition.isolated machine :=
  ⟨fun q => (nomatch q),fun q => nomatch q⟩

def exercise (i : ObjectId) (k : Key) (test : Objects.Value) : ProgramStep Unit :=
  (helper.lift id (FunctionMetadataComposition.probe hostile i k test true)).bind fun _ =>
    .done ()

variable {h t : Store} {i : ObjectId} {k : Key} {old test : Objects.Value} {e : Bool}
  {r : Request} {o : Object}

theorem exercise_iff {after : Store}
    (ok : Probe hostile h i k old test e after) :
    Runs machine (exercise i k test) h () t ↔ after = t := by
  obtain ⟨_,_,_,_,_,_,get,_,write,_,_,delete,_⟩ := ok
  have base := FunctionMetadataComposition.run_probe get write delete
  rw [exercise,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    have result := base.deterministic (helper_fits.runs_iff.mp ran).1
    exact result.2.trans (Runs.done_iff.mp last).2
  · rintro rfl
    exact ⟨old,after,helper_fits.runs_iff.mpr ⟨base,rfl⟩,.done⟩

def candidate (r : Request) : Descriptor → Option Objects.Value
  | .data v true visible true => if visible = r.enumerable then some v else none
  | _ => none

theorem candidate_iff {d : Descriptor} :
    candidate r d = some old ↔ d = .data old true r.enumerable true := by
  cases d with
  | accessor => constructor <;> intro bad <;> cases bad
  | data v w visible c =>
    cases w <;> cases c
    all_goals try constructor <;> intro bad <;> cases bad
    rw [candidate]
    split
    · rename_i eq; subst visible
      exact ⟨fun q => by cases q; rfl,fun q => by cases q; rfl⟩
    · rename_i ne
      exact ⟨fun q => (by cases q),fun q => by cases q; exact False.elim (ne rfl)⟩

def inspect (r : Request) (i : ObjectId) : ProgramStep Objects.Value :=
  fetch (fun h => h.node i) fun o =>
  choose (o.own (.string r.key)) fun desc =>
  choose (candidate r desc) .done

theorem inspect_iff :
    Runs machine (inspect r i) h old t ↔ t = h ∧ ∃ o, h.node i = some o ∧
      o.own (.string r.key) = some (.data old true r.enumerable true) := by
  rw [inspect,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨o,node,run⟩
    obtain ⟨d,own,rest⟩ := choose_iff.mp run
    obtain ⟨v,ok,last⟩ := choose_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
    exact ⟨rfl,o,node,own.trans (congrArg some (candidate_iff.mp ok))⟩
  · rintro ⟨rfl,o,node,own⟩
    exact ⟨o,node,choose_iff.mpr ⟨_,own,choose_iff.mpr
      ⟨old,candidate_iff.mpr rfl,.done⟩⟩⟩

def probe (r : Request) : ProgramStep Unit :=
  fetch r.target.id fun i =>
  (inspect r i).bind fun old =>
  (Flow.ObjectEffect.require (r.matches old) : ProgramStep Unit).bind fun _ =>
  choose (trial old) (exercise i (.string r.key))

theorem probe_iff :
    Runs machine (probe r) h () t ↔ Verified r h t := by
  rw [probe,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨i,base,run⟩
    obtain ⟨v,u,first,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨rfl,o,node,own⟩ := inspect_iff.mp first
    obtain ⟨_,_,second,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨expected,rfl⟩ := Flow.ObjectEffect.require_iff.mp second
    obtain ⟨w,selected,last⟩ := choose_iff.mp tail
    have endState := (exercise_iff (trip_probe hostile node own w)).mp last
    subst t
    exact ⟨i,v,w,base,expected,selected,trial_different selected,rfl,
      fun f => trip_probe f node own w⟩
  · rintro ⟨i,v,w,base,expected,selected,_,_,all⟩
    obtain ⟨o,_,_,_,node,own,_⟩ := all hostile
    exact ⟨i,base,Runs.bind_iff.mpr ⟨v,h,inspect_iff.mpr ⟨rfl,o,node,own⟩,
      Runs.bind_iff.mpr ⟨(),h,Flow.ObjectEffect.require_iff.mpr ⟨expected,rfl⟩,
        choose_iff.mpr ⟨w,selected,(exercise_iff (all hostile)).mpr rfl⟩⟩⟩⟩

end JsProof.Test262.Classes.PropertyFlow
