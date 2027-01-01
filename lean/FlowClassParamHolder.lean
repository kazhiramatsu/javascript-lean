import FlowClassParamFile
import Test262ObjectDefaults

/-! Install the method holder before invoking the common parameter
    program. Holder identity is a consequence of the trace even for a
    suspended body or a caught exception. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectDefaults.HolderFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

open Defaults (Env Event)
open Defaults.ParameterFlow (Code outer)

def install (owner : String) : Code Unit :=
  .read fun e => .write {e with globals := (owner,holder)::e.globals} (.done ())

def compile (p : Program) : Code (List Event) :=
  (install p.owner).bind fun _ => Defaults.ParameterFlow.compile p.core

def Traced (p : Program) (es : List Event) (t : Env) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (outer p.setup))
    (Flow.VM.start (.done es) t)

theorem core_trace {p es t} :
    Traced p es t ↔ Defaults.ParameterFlow.Traced p.core es t := by
  rw [Traced,Defaults.ParameterFlow.Traced,Flow.Linear.trace_iff,Flow.Linear.trace_iff]
  rw [compile,sequence]
  rfl

theorem identity {p es t} (trace : Traced p es t) :
    Defaults.lookup p.owner t.globals = some holder := by
  obtain ⟨_,_,_,_,start,done,_,_,rfl⟩ :=
    Defaults.ParameterFlow.traced_iff.mp (core_trace.mp trace)
  exact preserved_call (p := p) start done

theorem traced_iff {p es} : (∃ t, Traced p es t) ↔ Executed p es := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨l,a,gs,b,start,done,checked,eq,rfl⟩ :=
      Defaults.ParameterFlow.traced_iff.mp (core_trace.mp trace)
    exact ⟨l,a,gs,b,start,done,identity trace,checked,eq⟩
  · intro done
    obtain ⟨t,trace⟩ := Defaults.ParameterFlow.completes_iff.mpr done.completed
    exact ⟨t,core_trace.mpr trace⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ ∃ es t, Traced p es t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ObjectDefaults.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,good,es,t,trace⟩
    exact ⟨ts,p,l,r,good,es,traced_iff.mp ⟨t,trace⟩⟩
  · rintro ⟨ts,p,l,r,good,es,done⟩
    exact ⟨ts,p,l,r,good,es,traced_iff.mpr done⟩

end JsProof.Test262.ObjectDefaults.HolderFlow
