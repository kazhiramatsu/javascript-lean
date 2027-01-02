import FlowTypedArrayVisitsChecks
import FlowResizeIterationOpen

/-! Execute every loop independently, retaining duplicate iterations.
Both method families share the logical trace and the final assertions
but differ in the receiver validation performed for each constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeIteration
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
variable {e : Element} {le : Bool} {p : IteratorResize.Plan}
  {s t : IteratorResize.State} {b c : Block} {w u : Level} {out : Answer}
  {x : Row} {z : Final} {exit : IteratorResize.Exit} {fuel : Nat}
open TypedArrayFactoryComposition (required)
open ForOf.Resize (constructors)
abbrev Route := IteratorResize.Case → Final → Bool → Element → Prop

variable {route : Route} {a : IteratorResize.Case} {xs ys : List IteratorResize.Case}

def invoke (a : IteratorResize.Case) : Code Unit Unit :=
  require (a.src.region.endPos ≤ 4) <|
    (isolate {memory:=written 4} (logical a.plan 9)).bind fun result =>
      require (result.2.resized = true) <|
        require (a.wanted.check result = true) (.done ())

def CaseResult (a : IteratorResize.Case) (z : Final) :=
  a.src.region.endPos ≤ 4 ∧
  DataViewFlow.Trace (logical a.plan 9) {memory:=written 4} z.1 z.2 ∧
  z.2.resized = true ∧ a.wanted.valid z

theorem invoke_iff : DataViewFlow.Trace (invoke a) () () () ↔ ∃ z, CaseResult a z := by
  rw [invoke,required,DataViewFlow.Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨valid,z,_,step,check⟩
    obtain ⟨ran,rfl⟩ := isolate_iff.mp step
    obtain ⟨changed,more⟩ := require_iff.mp check
    exact ⟨z,valid,Flow.VM.execution_iff.mpr ran,changed,
      expected_iff.mp (require_iff.mp more).1⟩
  · rintro ⟨z,valid,step,changed,observed⟩
    exact ⟨valid,z,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp step,rfl⟩,
      require_iff.mpr ⟨changed,require_iff.mpr ⟨expected_iff.mpr observed,.done⟩⟩⟩

def Item (route : Route) (a : IteratorResize.Case) (z : Final) :=
  CaseResult a z ∧
    ∀ le enabled, Roster a.src.region (route a z le) (constructors enabled)

theorem array_item : Item Borrowed a z ↔ IteratorResize.Checked a z := by
  constructor
  · rintro ⟨⟨setup,run,resize,want⟩,all⟩
    exact ⟨setup,logical_iff.mp run,resize,want,fun le enabled =>
      (roster_iff fun _ => borrowed_iff).mp (all le enabled)⟩
  · intro old
    exact ⟨⟨old.setup,logical_iff.mpr old.execution,old.resized,old.asserts⟩,
      fun le enabled => (roster_iff fun _ => borrowed_iff).mpr (old.helper le enabled)⟩

theorem typed_item : Item Typed a z ↔ TypedRABIterator.Checked a z := by
  constructor
  · rintro ⟨⟨setup,run,resize,want⟩,all⟩
    exact ⟨setup,logical_iff.mp run,resize,want,fun le enabled =>
      (roster_iff fun _ => typed_callback).mp (all le enabled)⟩
  · intro old
    exact ⟨⟨old.setup,logical_iff.mpr old.execution,old.resized,old.asserts⟩,
      fun le enabled => (roster_iff fun _ => typed_callback).mpr (old.helper le enabled)⟩

def Batch (route : Route) (xs : List IteratorResize.Case) :=
  DataViewFlow.Trace (Flow.Series.compile invoke xs) () () () ∧
    ∀ a ∈ xs, ∃ z, Item route a z

theorem batch_iff : Batch route xs ↔ ∀ a ∈ xs, ∃ z, Item route a z := by
  refine ⟨And.right,fun all => ⟨TypedArrayVisits.each.mpr ?_,all⟩⟩
  intro a mem
  obtain ⟨z,result,_⟩ := all a mem
  exact invoke_iff.mpr ⟨z,result⟩

theorem append : Batch route (xs ++ ys) ↔ Batch route xs ∧ Batch route ys := by
  rw [batch_iff,batch_iff,batch_iff]
  constructor
  · exact fun all => ⟨fun a mem => all a (List.mem_append_left _ mem),
      fun a mem => all a (List.mem_append_right _ mem)⟩
  · rintro ⟨left,right⟩ a mem
    exact (List.mem_append.mp mem).elim (left a) (right a)

end JsProof.Test262.ResizeIteration
