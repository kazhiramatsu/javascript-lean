import JModelArrayProbeInstall
import FlowClassSpeciesEditStep

/-! This reader can invoke both mapping and editing methods. Neither
individual statement interpreter handles both classes by itself.
The failing call supplies the heap to the subsequent assertion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayProbeVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesProbes (Realm V Action Native Reference initial Invalid)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
variable {p : SpeciesProbes.Program} {h t u : Realm}

open Test262.SpeciesEdits (Statement)
open Flow.Linear.Commands (receipt)

def command : Statement → Code Unit
  | .common x => SpeciesScripts.SpeciesFlow.stmt x
  | s => SpeciesEdits.EditFlow.command s

theorem command_effect (x h) :
    effect (command x) h = (SpeciesEdits.step h x).map receipt := by
  cases x with
  | common s => exact SpeciesScripts.SpeciesFlow.statement_effect s h
  | invoke b k c => exact SpeciesEdits.EditFlow.command_effect (.invoke b k c) rfl h
  | throws f c => exact SpeciesEdits.EditFlow.command_effect (.throws f c) rfl h
  | index i k v => exact SpeciesEdits.EditFlow.command_effect (.index i k v) rfl h

def series (xs : List Statement) := Flow.Series.compile command xs

theorem sequence_iff {xs} :
    Runs machine (series xs) h () t ↔ SpeciesEdits.Sequence h xs t :=
  Flow.VM.execution_iff.symm.trans ((Flow.Linear.Commands.series_trace (walk:=SpeciesEdits.execute)
    command_effect (fun _ => rfl) (fun _ _ _ => rfl) xs).trans SpeciesEdits.execute_iff)

def invoke (name : String) : Action → ResultCode V
  | .map c _ => SpeciesScripts.SpeciesFlow.call (SpeciesProbes.call name c .map)
  | .filter c _ => SpeciesScripts.SpeciesFlow.call (SpeciesProbes.call name c .filter)
  | .edit m => SpeciesEdits.EditFlow.call ⟨m,.name name,false,[]⟩

def later : Action → List Statement
  | .map c n | .filter c n => [c.test n]
  | .edit _ => []

def caught (name : String) (kind : SpeciesScripts.Fault) (a : Action) : Code Unit :=
  series (a.statements name kind)

theorem caught_iff {name : String} {kind : SpeciesScripts.Fault} {a : Action} :
    Runs machine (caught name kind a) h () t ↔
      ∃ out u, Runs machine (invoke name a) h out u ∧
        SpeciesScripts.matchesError u kind out = true ∧ Runs machine (series (later a)) u () t := by
  cases a with
  | map c n | filter c n =>
    rw [caught,series,Action.statements,Flow.Series.cons,command]
    constructor
    · rintro ⟨u,cmd,rest⟩
      obtain ⟨out,ran,ok⟩ := SpeciesScripts.SpeciesFlow.raised.mp cmd
      exact ⟨out,u,ran,ok,rest⟩
    · rintro ⟨out,u,ran,ok,rest⟩
      exact ⟨u,SpeciesScripts.SpeciesFlow.raised.mpr ⟨out,ran,ok⟩,rest⟩
  | edit m =>
    rw [caught,series,Action.statements,Flow.Series.cons]
    constructor
    · rintro ⟨u,cmd,rest⟩
      obtain ⟨out,ran,ok⟩ := SpeciesEdits.EditFlow.caught.mp cmd
      exact ⟨out,u,ran,ok,rest⟩
    · rintro ⟨out,u,ran,ok,rest⟩
      exact ⟨u,SpeciesEdits.EditFlow.caught.mpr ⟨out,ran,ok⟩,rest⟩

end JsProof.JSCert.Registered.ArrayProbeVM
