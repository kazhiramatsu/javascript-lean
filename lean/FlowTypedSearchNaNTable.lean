import FlowTypedSearchNaNHistory
import FlowTypedArrayVisitsChecks

/-!
Replay every permitted decoding under all backing stores. The helper
selects floating-only or numeric constructors in the original order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchNaNComposition
open Objects Flow.Linear TypedSearchNaN
open TypedArrays (Element)
open TypedArrayFamily (Features Visits Factory)
open ByteConversions (Column)
open DataViewFlow (Trace)
open DataViews (History Encoding Admits)
open TypedColumnPlans (prepare prepared_iff)
open TypedSearchComposition (Env Ready execute execute_iff queries_iff unique)
variable {e : Element} {f : Factory} {le half : Bool} {flags : Features}
  {pick : Encoding} {log : History} {ys : Column} {env : Env}
  {b : Batch} {p : TypedSearchNaN.Program} {strict : Bool}


open TypedArrayVisits (Across across_iff)
open TypedColumn (image)

def needs (b : Batch) (le : Bool) (f : Factory) (e : Element) :=
  ∀ ys log, Trace (prepare b.raw e f le) () (ys,log) () →
    ∀ pick, Admits pick log → ∀ c ∈ b.calls,
      Ready (image true b.raw e f le pick log) ys c

theorem visit_iff :
    needs b le f e ∧ (∀ arg, Trace (callback b le arg f e) () () ()) ↔ Checked b e f le := by
  constructor
  · rintro ⟨safe,actions⟩
    obtain ⟨ys,log,prepared,_⟩ := callback_iff.mp
      (actions (DataViews.Update.word,TypedSearchComposition.idle))
    refine ⟨ys,log,prepared_iff.mp prepared,⟨_,TypedColumnPlans.nonvacuous prepared⟩,
      fun pick ok => queries_iff.mp ⟨fun h => (nomatch h),safe ys log prepared pick ok,?_⟩⟩
    intro env
    obtain ⟨_,_,another,done⟩ := callback_iff.mp (actions (pick,env))
    cases unique prepared another
    rw [view,unchanged ok] at done
    exact (execute_iff.mp done).2
  · rintro ⟨ys,log,built,_,all⟩
    have prepared := prepared_iff.mpr built
    constructor
    · intro xs mem setup pick ok
      cases unique prepared setup
      exact (queries_iff.mpr (all pick ok)).2.1
    · rintro ⟨pick,env⟩
      have a := queries_iff.mpr (all _ (permitted (b:=b) prepared pick))
      exact callback_iff.mpr ⟨_,_,prepared,execute_iff.mpr ⟨a.1,a.2.2 env⟩⟩

theorem table_iff {fs : List Factory} :
    Across (needs b le) (callback b le) (roster b.floating half) fs ↔
    Factories b half le fs := by
  rw [across_iff (good:=fun f e => Checked b e f le) (fun _ _ => visit_iff)]
  refine ⟨ordered,?_⟩
  intro all
  induction all with
  | done => exact fun _ h => nomatch h
  | next one _ ih =>
    intro f m
    cases m with
    | head => exact one
    | tail _ h => exact ih f h

def run (flags : Features) (half le : Bool) (pair : Encoding × Env)
    (b : Batch) : Code Unit Unit :=
  (TypedArrayVisits.table (callback b le pair) (roster b.floating half) flags.factories).bind
    fun _ => .done ()

theorem run_iff {arg : Encoding × Env} :
    Trace (run flags half le arg b) () () () ↔
      Trace (TypedArrayVisits.table (callback b le arg) (roster b.floating half) flags.factories)
        () (TypedArrayVisits.expected (roster b.floating half) flags.factories) () := by
  rw [run,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨report,⟨⟩,rows,_⟩
    have result := (TypedArrayVisits.table_iff
      (step:=callback b le arg)
      (good:=fun f e => Trace (callback b le arg f e) () () ())
      (fun _ _ => Iff.rfl)).mp (Flow.VM.execution_iff.mpr rows)
    rw [← result.1]
    exact Flow.VM.execution_iff.mpr rows
  · intro rows
    exact ⟨_,(),Flow.VM.execution_iff.mp rows,.done⟩

end JsProof.Test262.TypedSearchNaNComposition
