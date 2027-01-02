import FlowClassRegExpCellCommands

/-! A cut between commands carries the same matcher, flags and heap into
    the next segment. The global var is reserved only once at program entry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCell.CellFlow
open Objects
open Values (Text)
open StringScripts (World)
open StringScripts.StringFlow (fire fires Code)
open StringFlags (Scope Realm)
open RegExpSetSite (Language Literal createRx)
open RegExpSetSite.SiteFlow (Engine Models codePoint codePoint_models evaluate evaluate_iff
  observed_iff createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Flow (Runs)
open Flow.Linear (machine sequence effect effect_of_implements Cell fetch)
variable {α : Type} {m : Language α} {exe : Engine α}
open RegExpBirth.BirthFlow (reserve reserved)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpModifier (initial)

def Trace (m : Language α) (exe : Engine α) (name : Option String) (r : Frame α)
    (cs : List Command) (t : Frame α) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (command m exe name) cs) r) (Flow.VM.start (.done ()) t)

theorem append {r name t cs tail} :
    Trace m exe name r (cs ++ tail) t ↔
      ∃ u, Trace m exe name r cs u ∧ Trace m exe name u tail t :=
  Flow.Series.trace_append

theorem trace_iff (ok : Models exe m) {r name cs t} :
    Trace m exe name r cs t ↔ execute m name r cs = some t := by
  rw [Trace,Flow.VM.execution_iff]
  induction cs generalizing r with
  | nil =>
    rw [Flow.Series.empty,execute]
    exact ⟨congrArg some,Option.some.inj⟩
  | cons c cs ih =>
    rw [Flow.Series.cons,execute,Option.bind_eq_bind,Assign.bind_some_iff]
    exact ⟨fun ⟨u,ran,tail⟩ => ⟨u,(command_iff ok).mp ran,ih.mp tail⟩,
      fun ⟨u,ran,tail⟩ => ⟨u,(command_iff ok).mpr ran,ih.mpr tail⟩⟩

theorem lifted {r name t} : start α r name = some t ↔ Started α r name t := by
  refine ⟨started,?_⟩
  intro ok
  cases ok with
  | none => rfl
  | bound hit => rw [start,reserve_iff.mp (reserved.mpr hit)]; rfl

def scriptPlan (m : Language α) (exe : Engine α) (p : Program) :=
  (enter α p.name).bind fun _ => Flow.Series.compile (command m exe p.name) p.body

def ScriptTrace (m : Language α) (exe : Engine α) (p : Program) (t : Frame α) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan m exe p) ⟨initial,none⟩) (Flow.VM.start (.done ()) t)

theorem script_iff (ok : Models exe m) {p t} : ScriptTrace m exe p t ↔ dispatch m p = some t := by
  rw [ScriptTrace,Flow.VM.execution_iff,scriptPlan,Runs.bind_iff,dispatch,Option.bind_eq_bind,
    Assign.bind_some_iff]
  exact ⟨fun ⟨_,u,ready,ran⟩ =>
    ⟨u,lifted.mpr (enter_iff.mp ready),(trace_iff ok).mp (Flow.VM.execution_iff.mpr ran)⟩,
    fun ⟨u,ready,ran⟩ =>
    ⟨(),u,enter_iff.mpr (lifted.mp ready),Flow.VM.execution_iff.mp ((trace_iff ok).mpr ran)⟩⟩

end JsProof.Test262.RegExpCell.CellFlow
