import FlowTlaKeyTrace
import FlowTlaKeyReport
import FlowClassComputedFile

/-! Lowering records numeric operands from all parsed sources. The
clock-only trace checks that list against the exact clock boundaries
returned by execution with the class heap. No replay mutates the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaKeyComposition
open ModuleAwaitKeys (number event result Awaited Suspensions)
open ModuleAwait (Clock)
open Flow (Runs)
open Values
open Classes
open Classes.WithComputed (State Stage Item Subject Assertion Receiver Access)
open Classes.ComputedFlow (Queue world)
open ModuleAwaitKeys (named Accessed Driver)
open Flow.Linear.Pair (left right left_then right_then left_iff right_iff)

structure Trace (p : ModuleAwaitKeys.Program) (verdict : Bool) : Prop where
  ran : ∃ c d last final, Run p.code c d last verdict final ∧ Schedule c p.values d ∧
    last.history = p.values.map event ++ [(.moduleDone,result)] ∧
    last.history.length = p.code.items.length + p.code.statements.length + 1
  reports : Reports p.code.statements.length verdict
  projected : verdict = true → ComputedFlow.Success p.code

variable {p : ModuleAwaitKeys.Program} {b : Bool}

theorem trace_iff : Trace p b ↔ ModuleAwaitKeys.Execution p b := by
  constructor
  · rintro ⟨⟨c,d,last,final,run,schedule,history⟩,reports,ok⟩
    obtain ⟨boot,body,delivery⟩ := run_iff.mp run
    obtain ⟨first,start,driver⟩ := computation_iff.mp body
    exact ⟨⟨first,c,d,last,final,start,boot,schedule_iff.mp schedule,driver,
      TlaComposition.delivery_iff.mp delivery,delivery.observed,delivery.observed.clean,history⟩,
      reports_iff.mp reports,fun eq => ComputedFlow.success_iff.mp (ok eq)⟩
  · rintro ⟨⟨first,c,d,last,final,start,boot,schedule,driver,finished,_,_,history⟩,reports,ok⟩
    exact ⟨⟨c,d,last,final,run_iff.mpr ⟨boot,computation_iff.mpr ⟨first,start,driver⟩,
      TlaComposition.delivery_iff.mpr finished⟩,schedule_iff.mpr schedule,history⟩,
      reports_iff.mpr reports,fun eq => ComputedFlow.success_iff.mpr (ok eq)⟩

theorem Trace.unique {other : Bool} (x : Trace p b) (y : Trace p other) : b = other := by
  obtain ⟨_,_,_,_,first,_⟩ := x.ran
  obtain ⟨_,_,_,_,second,_⟩ := y.ran
  exact (first.unique second).2.2.1

theorem Trace.supply (x : Trace p b) :
    ∃ c d last final, Run p.code c d last b final ∧
      d.engine.fresh = c.engine.fresh + p.values.length ∧
      ModuleAwait.clean last ∧
      last.history = p.values.map event ++ [(.moduleDone,result)] := by
  obtain ⟨c,d,last,final,first,schedule,history,_⟩ := x.ran
  exact ⟨c,d,last,final,first,schedule.exact.2,(run_iff.mp first).2.2.observed.clean,history⟩

def Outcome (files : List Modules.File) (b : Bool) : Prop :=
  ∃ f header body ts p, files = [f] ∧ Modules.fileFormat f.name = some .javascript ∧
    f.source = header ++ body ∧ headerOK header = true ∧ ModuleAwaitKeys.lexAll body = .ok ts ∧
    ModuleAwaitKeys.parse ts = some p ∧ ModuleAwaitKeys.Parsed ts p ∧
    Modules.Links (ModuleAwaitKeys.table f.name) f.name .ready ∧ Trace p b

abbrev Pass (files : List Modules.File) := Outcome files true

theorem outcome_iff {files : List Modules.File} : Outcome files b ↔ ModuleAwaitKeys.Outcome files b := by
  constructor
  · rintro ⟨f,h,u,ts,code,one,format,bind,comment,tokens,parsed,proof,linked,trace⟩
    exact ⟨f,h,u,ts,code,one,format,bind,comment,tokens,parsed,proof,linked,trace_iff.mp trace⟩
  · rintro ⟨f,h,u,ts,code,one,format,bind,comment,tokens,parsed,proof,linked,trace⟩
    exact ⟨f,h,u,ts,code,one,format,bind,comment,tokens,parsed,proof,linked,trace_iff.mpr trace⟩

theorem pass_iff {files : List Modules.File} : Pass files ↔ ModuleAwaitKeys.Pass files :=
  outcome_iff

theorem reached {files header body b} (ok : ModuleAwaitKeys.probeParts files header body = some b) :
    Outcome files b := outcome_iff.mpr (ModuleAwaitKeys.reached ok)

theorem sound {files header body} (ok : ModuleAwaitKeys.check files header body = true) : Pass files :=
  pass_iff.mpr (ModuleAwaitKeys.sound ok)

end JsProof.Test262.TlaKeyComposition
