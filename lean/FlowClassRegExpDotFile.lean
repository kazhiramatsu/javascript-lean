import FlowClassRegExpDotInstall

/-! The cursor starts once the two lookups have succeeded. Return the whole
    iterator state so both exhaustion and the final heap are observable. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDot.DotFlow
open Objects
open Objects.Iteration
open Objects.RegExpDot (admitted)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V allocate)
open Flow (Runs)
open Flow.Linear (machine Confirms expectTrue sequence effect isolate)
open RegExpAttempt.AttemptFlow (assertion exact_test)
open RegExpMatch.AccessFlow (check_effect checked)

def program (p : Program) : Code (Unit × Indexed.World State) :=
  (prepare p.first p.second).bind fun i => .read fun h =>
    isolate (Indexed.start h i .value) (Flow.IndexedLoop.walk layout (visit p) items)

def Trace (p : Program) (z : Indexed.World State) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done ((),z)) (iterator p.first p.second).2)

theorem run_iff {p z} : Trace p z ↔ run p = some z := by
  rw [Trace,Flow.Linear.trace_iff,program,sequence,ready]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [effect,← Flow.Linear.runs_iff,Flow.Linear.isolate_iff]
  exact ⟨fun ⟨steps,_⟩ =>
      (Flow.IndexedLoop.trace_iff (body_models p)).mp (Flow.VM.execution_iff.mpr steps),
    fun done => ⟨Flow.VM.execution_iff.mp ((Flow.IndexedLoop.trace_iff (body_models p)).mpr done),rfl⟩⟩

theorem trace_iff {p z} : Trace p z ↔ Observed p z :=
  run_iff.trans ⟨observed,fun ok => ArrayBody.drain_iff.mpr ok.iterated⟩

def Complete (p : Program) := ∃ z, Trace p z

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,ran⟩ => ⟨installed ..,t,trace_iff.mp ran⟩,fun ⟨_,t,ok⟩ => ⟨t,trace_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpDot.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpDot.DotFlow
