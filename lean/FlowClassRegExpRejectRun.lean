import FlowClassRegExpRejectStep

/-! Concatenate probe sequences at the actual post-catch heap. -/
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

def History (p : Program) (h : World) (xs : List Probe) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (row p) xs) h)
    (Flow.VM.start (.done ()) t)

theorem append {xs ys} :
    History p h (xs ++ ys) t ↔ ∃ w, History p h xs w ∧ History p w ys t :=
  Flow.Series.trace_append

theorem run_iff {xs} :
    History p h xs t ↔ run p h xs = some t := by
  rw [History,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩
  | cons i is ih =>
    rw [Flow.Series.cons,run,Assign.bind_some_iff]
    exact exists_congr fun _ => and_congr step_iff ih

theorem history_iff {xs} :
    History p h xs t ↔ Trace p h xs t := by
  rw [run_iff]
  refine ⟨traced,?_⟩
  intro trace
  induction trace with
  | nil => rfl
  | cons head _ tail =>
    rw [run,step_iff.mp (row_iff.mpr head)]
    exact tail

def program (p : Program) : Code Unit :=
  (expectTrue (Strings.allowed p.subject)).bind fun _ =>
    (install p.gate).bind fun _ => Flow.Series.compile (row p) p.items

def File (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial.heap)
    (Flow.VM.start (.done ()) t)

theorem file_iff : File p t ↔
    Values.Text.Representable p.subject ∧ ∃ h, Began p.gate h ∧ Trace p h p.items t := by
  rw [File,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,seen,rest⟩
    obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp seen
    obtain ⟨_,w,boot,ran⟩ := Runs.bind_iff.mp rest
    exact ⟨Strings.allowed_iff.mp valid,w,began_iff.mp boot,
      history_iff.mp (Flow.VM.execution_iff.mpr ran)⟩
  rintro ⟨valid,w,boot,ran⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨Strings.allowed_iff.mpr valid,rfl⟩,
    .bind (began_iff.mpr boot) (Flow.VM.execution_iff.mp (history_iff.mpr ran))⟩

end JsProof.Test262.RegExpMatchReject.RejectFlow
