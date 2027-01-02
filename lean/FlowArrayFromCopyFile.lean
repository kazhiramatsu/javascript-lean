import FlowArrayFromCopyConstructor
import FlowTypedArrayVisitsChecks

/-! Each try has its own realm. After execution, read the poison bit,
counter, exception identity and source descriptor map in that order.
The file theorem keeps the original lexer, parser and strict wrapper. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopyComposition
open Flow.Linear (Code effect machine insist fetch)
open Flow (Runs)
open Flow.FromPlan (target arrayTarget attempt)
open Objects (ObjectId)
open IteratorCopy
variable {a : Attempt} {p : IteratorCopy.Program} {z : ResultState}

open DataViewFlow (Trace)

def observe (a : Attempt) (z : ResultState) : Code Unit Unit :=
  .read fun _ => Flow.Linear.require (z.heap.extra.bad = false) <|
  .read fun _ => Flow.Linear.require (z.heap.extra.count = a.count.map Counter.expected) <|
  .read fun _ => Flow.Linear.require (errorOK a.expect z = true) <|
  .read fun _ => Flow.Linear.require (z.heap.node Id.src = some (source a.source)) (.done ())

theorem observe_iff :
    Runs machine (observe a z) () () () ↔ observation a z = true := by
  rw [observed_iff,observe]
  repeat rw [Runs.read_iff,Flow.Linear.require_iff]
  rw [Runs.done_iff,and_iff_left rfl,and_iff_left rfl]

def check (a : Attempt) := (run a).bind (observe a)

theorem check_iff :
    Trace (check a) () () () ↔ ∃ z, a.run = some z ∧ Verified a z := by
  rw [Trace,Flow.VM.execution_iff,check,Runs.bind_iff]
  constructor
  · rintro ⟨result,⟨⟩,exec,seen⟩
    have exactRun := run_iff.mp exec
    obtain ⟨valid,count,err,kept⟩ := observed_iff.mp (observe_iff.mp seen)
    exact ⟨result,exactRun,Objects.Iteration.ArrayFrom.sound exactRun,valid,count,err,kept⟩
  · rintro ⟨result,exec,valid⟩
    exact ⟨result,(),run_iff.mpr exec,observe_iff.mpr
      (observed_iff.mpr ⟨valid.supported,valid.counter,valid.error,valid.preserved⟩)⟩

def Checked (p : IteratorCopy.Program) :=
  p.attempts ≠ [] ∧ Trace (Flow.Series.compile check p.attempts) () () ()

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,TypedArrayVisits.each,Passed]
  exact ⟨fun ⟨n,all⟩ => ⟨n,fun a m => check_iff.mp (all a m)⟩,
    fun ⟨n,all⟩ => ⟨n,fun a m => check_iff.mpr (all a m)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorCopy.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (IteratorCopy.passBoth bind comment lex read checked mode)

end JsProof.Test262.IteratorCopyComposition
