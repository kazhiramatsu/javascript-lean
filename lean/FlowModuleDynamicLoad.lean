import FlowModuleExec
import Test262ModuleDynamic

/-!
Retain the original host, syntax and link witnesses verbatim. Only an
evaluation failure needs a throwing module program. A missing dependency
requires a declared absent path and an empty fixture list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDynamicComposition
open ModuleDynamic (State Scheduler Frame Reaction Cause layout returned assertionFailed)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleDynamic (Host Argument Rejects)

def Failure (host : Host) (argument : Argument) : Cause → Prop
  | .evaluation e =>
    ∃ path db ops result, argument = .string path ∧ host.valid path = true ∧
      Modules.table host.files = some db ∧ Modules.Links db path .ready ∧
      Modules.leaf db {name := path} true = some ops ∧
      ModuleExecComposition.Trace (fun _ => none) ops result ∧ result.error = some e
  | other => Rejects host argument other

variable {host : Host} {arg : Argument} {c : Cause}

theorem failure_iff : Failure host arg c ↔ Rejects host arg c := by
  cases c with
  | evaluation e =>
    rw [Failure]
    constructor
    · rintro ⟨_,_,_,_,rfl,valid,table,link,leaf,trace,thrown⟩
      exact .evaluation valid table link leaf (ModuleExecComposition.trace_iff.mp trace) thrown
    · intro rejects
      cases rejects with
      | evaluation valid table link leaf run thrown =>
        exact ⟨_,_,_,_,rfl,valid,table,link,leaf,ModuleExecComposition.trace_iff.mpr run,thrown⟩
  | _ => exact Iff.rfl

theorem missing (h : Failure host arg .unavailable) :
    ∃ path, arg = .string path ∧ host.valid path = true ∧
      host.absent = some path ∧ host.files = [] := by
  cases failure_iff.mp h with
  | unavailable valid absent empty => exact ⟨_,rfl,valid,absent,empty⟩

theorem reported {e : Runtime.Error} (h : Failure host arg (.evaluation e)) :
    ∃ path db ops log, arg = .string path ∧ host.valid path = true ∧
      Modules.table host.files = some db ∧ Modules.Links db path .ready ∧
      Modules.leaf db {name := path} true = some ops ∧
      ModuleExecComposition.Trace (fun _ => none) ops ⟨log,some e⟩ := by
  rw [Failure] at h
  obtain ⟨path,db,ops,⟨log,err⟩,a,b,d,k,l,ran,raised⟩ := h
  change err = some e at raised
  subst err
  exact ⟨path,db,ops,log,a,b,d,k,l,ran⟩

end JsProof.Test262.ModuleDynamicComposition
