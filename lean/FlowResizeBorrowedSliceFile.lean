import FlowResizeBorrowedSlicePath
import FlowResizeSliceSeed
import FlowResizeAtLogical
import FlowTypedArrayVisits
import Test262IteratorResizeSlice

/-! Run the cases in source order and the enabled constructor list
in helper order. Retain both byte orders and the exact entry image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open IteratorResizeSlice (reset)
open IteratorSearch (argument update)
open TypedResizeComposition (snapshot snapshot_iff adjust adjust_iff)
variable {c : Scenario} {q : Check} {qs : List Check}
open Objects.DataViews (zeros)
open TypedArrayFamily (visits_iff)
open TypedArrayVisits (visit visit_iff)
open ForOf.Resize (constructors)
variable {xs : List Scenario} {kinds : List Element}

structure Complete (c : Scenario) (le : Bool) (e : Element) : Prop where
  size : c.size ≤ 8
  alignment : (c.region.view e).offset % e.bytes = 0 ∧ (c.region.view e).Fits (c.size*e.bytes)
  helper : ResizeAt.Helpers e
  nonempty : c.checks ≠ []
  execution : ∃ b, ResizeSlice.Seed e le c.size c.writes b ∧
    Trace (snapshot e le c.init b) () () () ∧ Finished c e le c.init IteratorSearch.start b c.checks

theorem complete_iff : Complete c le e ↔ IteratorResizeSlice.Complete c le e := by
  constructor
  · rintro ⟨size,align,helper,seen,b,seed,before,run⟩
    have image := snapshot_iff.mp before
    exact ⟨size,align,ResizeAt.helpers_iff.mp helper,seen,b,ResizeSlice.seed_iff.mp seed,
      image,(steps_iff image).mp run⟩
  · rintro ⟨size,align,helper,seen,b,seed,image,run⟩
    exact ⟨size,align,ResizeAt.helpers_iff.mpr helper,seen,b,ResizeSlice.seed_iff.mpr seed,
      snapshot_iff.mpr image,(steps_iff image).mpr run⟩

def trial (c : Scenario) (e : Element) : Code Unit Unit :=
  (isolate (c.init,IteratorSearch.start) (Flow.Series.compile (command c e) c.checks)).bind fun _ => .done ()

theorem trial_run (ok : Complete c le e) : Trace (trial c e) () () () := by
  obtain ⟨_,_,_,_,_,path,_⟩ := ok.execution
  exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨_,_,Flow.Linear.isolate_iff.mpr
    ⟨Flow.VM.execution_iff.mp (trace path),rfl⟩,.done⟩)

def group (kinds : List Element) (c : Scenario) : Code Unit Unit :=
  (visit (trial c) kinds).bind fun _ => .done ()

theorem run_group (ok : TypedArrayFamily.Visits (IteratorResizeSlice.Complete c le) kinds) :
    Trace (group kinds c) () () () := by
  have loop : Trace (visit (trial c) kinds) () kinds () :=
    visit_iff.mpr ⟨rfl,fun e m => trial_run (complete_iff.mpr (visits_iff.mp ok e m))⟩
  exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp loop,.done⟩)

structure Passed (xs : List Scenario) : Prop where
  nonempty : xs ≠ []
  loop : ∀ c ∈ xs, ∀ le enabled, TypedArrayFamily.Visits (Complete c le) (constructors enabled)
  replay : ∀ enabled, Trace (visit (group (constructors enabled)) xs) () xs ()

theorem passed_iff : Passed xs ↔ IteratorResizeSlice.Passed xs :=
  ⟨fun ok => ⟨ok.nonempty,fun c m le enabled => visits_iff.mpr fun e member =>
    complete_iff.mp (visits_iff.mp (ok.loop c m le enabled) e member)⟩,
   fun ok => ⟨ok.nonempty,fun c m le enabled => visits_iff.mpr fun e member =>
    complete_iff.mpr (visits_iff.mp (ok.loop c m le enabled) e member),
    fun enabled => visit_iff.mpr ⟨rfl,fun c m => run_group (ok.loop c m false enabled)⟩⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source cases, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells IteratorResizeSlice.read true cases source ∧ Passed cases

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorResizeSlice.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,h,c,lex,ok⟩ => ⟨pre,src,items,h,c,lex,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,h,c,lex,ok⟩ => ⟨pre,src,items,h,c,lex,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : IteratorResizeSlice.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (IteratorResizeSlice.Staged.passBoth cert bind comment strict)

end JsProof.Test262.BorrowedSlice
