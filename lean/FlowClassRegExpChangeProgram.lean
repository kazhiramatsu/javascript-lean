import FlowClassRegExpChangeRun

/-! The checked plan computes the exact result of dispatch. The observational
    plan characterizes the original existential execution judgment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)
open StringFlags (prototype)

def program (policy : Policy) (p : Program) : Plan Unit :=
  (beginScript p.name p.source).bind fun i =>
    Flow.Series.compile (command policy p.name i) p.commands

def ScriptTrace (policy : Policy) (p : Program) (t : Machine) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program policy p) initial) (Flow.VM.start (.done ()) t)

theorem enter_iff {policy p} :
    ScriptTrace policy p t ↔ ∃ i m, start p.name p.source = some (i,m) ∧
      Trace policy p.name i m p.commands t := by
  rw [ScriptTrace,Flow.VM.execution_iff,program,Runs.bind_iff]
  exact ⟨fun ⟨_,_,ready,rest⟩ => ⟨_,_,begin_iff.mp ready,Flow.VM.execution_iff.mpr rest⟩,
    fun ⟨_,_,ready,rest⟩ => ⟨_,_,begin_iff.mpr ready,Flow.VM.execution_iff.mp rest⟩⟩

theorem exact_iff {p} : ScriptTrace .checked p t ↔ dispatch p = some t := by
  rw [enter_iff,dispatch,Option.bind_eq_bind,Assign.bind_some_iff]
  exact ⟨fun ⟨i,u,ready,ran⟩ => ⟨(i,u),ready,trace_iff.mp ran⟩,
    fun ⟨⟨i,u⟩,ready,ran⟩ => ⟨i,u,ready,trace_iff.mpr ran⟩⟩

theorem check_iff {p} : (∃ t, ScriptTrace .checked p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,hit⟩
    rw [check,exact_iff.mp hit]
    rfl
  intro ok
  cases hit : dispatch p with
  | none => rw [check,hit] at ok;cases ok
  | some t => exact ⟨t,exact_iff.mpr hit⟩

def Complete (p : Program) := ∃ t, ScriptTrace .observed p t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨i,m,first,last⟩ := enter_iff.mp ran
    exact ⟨i,m,t,started first,makes last⟩
  rintro ⟨i,m,t,first,last⟩
  obtain ⟨u,entry,eq⟩ := start_again first
  obtain ⟨_,trace,_⟩ := replay eq last
  exact ⟨_,enter_iff.mpr ⟨i,u,entry,trace⟩⟩

theorem checked_observation {p} (ok : ScriptTrace .checked p t) :
    ∃ u, ScriptTrace .observed p u ∧ Same t u := by
  obtain ⟨i,m,entry,trace⟩ := enter_iff.mp ok
  obtain ⟨_,seen,kept⟩ := checked_replays trace
  exact ⟨_,enter_iff.mpr ⟨i,m,entry,seen⟩,kept⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
