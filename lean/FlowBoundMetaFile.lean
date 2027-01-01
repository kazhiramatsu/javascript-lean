import FlowBoundLinks

/-! Preserve observations, including descriptor helpers which delete a
field or read a value after a throwing getter. The entire command list
executes against one store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundLinks
open BoundMetadata
open DescriptorScripts (Store)
open Flow.ObjectEffect (prepare prepare_iff)
open Flow.Observation (record exit)
open Flow.Forward.Profile (Sys)

def checkResult (helper : Bool) (c : Command) (a : Flow.Exit Nat) : Script Unit :=
  match record a with
  | none => .blocked "unsupported bind completion"
  | some r => prepare (fun h => inspect helper c (r,h))

def command (helper : Bool) (c : Command) : Script Unit :=
  match c.request with
  | none => prepare (fun h => before h c)
  | some r => (request r).bind (checkResult helper c)

def scriptPlan (helper : Bool) := Flow.Series.compile (command helper)

variable {sys : Sys DescriptorScripts.State} {h t u : Store} {c : Command}
  {helper : Bool} {cs xs ys : List Command}

theorem command_iff :
    Flow.Runs sys (command helper c) h () t ↔ BoundMetadata.Step helper h c t := by
  unfold command BoundMetadata.Step
  cases c.request with
  | none => exact prepare_iff
  | some r =>
    rw [Flow.Runs.bind_iff]
    constructor
    · rintro ⟨a,b,ran,last⟩
      rw [checkResult] at last
      cases hit : record a with
      | none => rw [hit] at last; cases last
      | some out =>
        rw [hit] at last
        rw [Flow.Observation.record_sound hit] at ran
        exact ⟨(out,b),request_iff.mp ran,prepare_iff.mp last⟩
    · rintro ⟨⟨out,b⟩,issued,ok⟩
      refine ⟨_,_,request_iff.mpr issued,?_⟩
      rw [checkResult,Flow.Observation.record_exit]
      exact prepare_iff.mpr ok

theorem sequence_iff :
    Flow.Runs sys (scriptPlan helper cs) h () t ↔ Steps helper h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [scriptPlan,Flow.Series.empty]
    exact ⟨fun eq => (by cases eq; exact .nil),fun ran => by cases ran; rfl⟩
  | cons c more ih =>
    rw [scriptPlan,Flow.Series.cons]
    constructor
    · rintro ⟨_,here,rest⟩; exact .more (command_iff.mp here) (ih.mp rest)
    · intro steps
      cases steps with
      | more here rest => exact ⟨_,command_iff.mpr here,ih.mpr rest⟩

def Executes (helper : Bool) (h : Store) (cs : List Command) (t : Store) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan helper cs) h)
    (Flow.VM.start (.done ()) t)

theorem execution_iff : Executes helper h cs t ↔ Steps helper h cs t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Executes helper h (xs ++ ys) t ↔
    ∃ mid, Executes helper h xs mid ∧ Executes helper mid ys t :=
  Flow.Series.trace_append

theorem unique (a : Executes helper h cs t) (b : Executes helper h cs u) : t = u :=
  ((Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)).2

def Accepted (helper : Bool) (cs : List Command) : Prop :=
  cs.any Command.observation = true ∧ ∃ t, Executes helper BoundMetadata.start cs t

theorem accepted_iff : Accepted helper cs ↔ Verified helper cs :=
  and_congr_right fun _ => exists_congr fun _ => execution_iff

def Pass (helper strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ intact ts = true ∧
    reader ts.length (ts.map Lex.Token.kind) = some p ∧ Accepted helper p

theorem pass_iff {strict src} : Pass helper strict src ↔ BoundMetadata.Pass helper strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => accepted_iff

end JsProof.Test262.BoundLinks
