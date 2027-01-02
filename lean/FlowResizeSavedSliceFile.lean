import FlowResizeSavedSliceSteps
import FlowResizeAtLogical
import FlowTypedArrayVisits

/-! Replay the parsed actions in order for every enabled constructor.
Every trial starts with a fresh table of saved results. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RetainedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorSavedSlice (Query Saved install)
open IteratorStable (Action Mutation empty)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open Flow.Linear (isolate isolate_iff)
open TypedResizeComposition (snapshot snapshot_iff)
open BorrowedSlice (Measured measured_iff Probe probe_iff invoke invoked_iff compare_iff)
variable {e : Element} {le : Bool} {table : Views} {env : Saved} {s : Buffer}
  {b t : Block} {q : Query} {i : Nat} {h : Memory} {edit : Mutation}
  {op : Action Query} {ops more : List (Action Query)}
open IteratorSavedSlice (blank)
open TypedArrayFamily (visits_iff)
open TypedArrayVisits (visit visit_iff)
open ForOf.Resize (constructors)
variable {p : IteratorSavedSlice.Script}

def Performed (p : IteratorSavedSlice.Script) (le : Bool) (e : Element) :=
  ResizeAt.Helpers e ∧ Finished p.setup.views e le blank (empty p.setup.initial)
    (extent e p.setup.initial zeros) p.actions

theorem performed_iff : Performed p le e ↔ IteratorSavedSlice.Performs p le e :=
  and_congr ResizeAt.helpers_iff steps_iff

def trial (p : IteratorSavedSlice.Script) (e : Element) : Code Unit Unit :=
  (isolate (blank,empty p.setup.initial)
    (Flow.Series.compile (command p.setup.views e) p.actions)).bind fun _ => .done ()

theorem trial_run (ok : Performed p le e) : Trace (trial p e) () () () := by
  obtain ⟨_,_,path,_⟩ := ok.2
  exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr
    ⟨Flow.VM.execution_iff.mp (trace path),rfl⟩,.done⟩)

def Passed (p : IteratorSavedSlice.Script) :=
  p.setup.Ready ∧ p.declarations = [] ∧
    ∀ le enabled, TypedArrayFamily.Visits (Performed p le) (constructors enabled) ∧
      Trace (visit (trial p) (constructors enabled)) () (constructors enabled) ()

theorem passed_iff : Passed p ↔ IteratorSavedSlice.Passed p := by
  constructor
  · rintro ⟨setup,vacant,loop⟩
    exact ⟨setup,vacant,fun le enabled => visits_iff.mpr
      fun e m => performed_iff.mp (visits_iff.mp (loop le enabled).1 e m)⟩
  · intro ok
    refine ⟨ok.setup,ok.only,fun le enabled => ?_⟩
    have each := fun e m => performed_iff.mpr (visits_iff.mp (ok.loop le enabled) e m)
    exact ⟨visits_iff.mpr each, visit_iff.mpr ⟨rfl,fun e m => trial_run (each e m)⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells IteratorSavedSlice.read true items source ∧
    IteratorSavedSlice.Staged.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorSavedSlice.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : IteratorSavedSlice.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (IteratorSavedSlice.Staged.passBoth cert bind comment strict)

end JsProof.Test262.RetainedSlice
