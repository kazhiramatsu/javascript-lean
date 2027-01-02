import FlowTypedTransferObserve
import FlowTypedArrayVisitsChecks
import FlowTypedSequenceGrid

/-! A single frame bound suffices for finite lists and finite helper
tables. Universal side conditions such as agreement on all physical
byte orders remain external to the event stream. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransferPlans
open Flow.Linear (Code expansion machine effect isolate)
open Flow.TypedTransfer (Port Models drive bounded_iff)
open Objects (Heap)
open Objects.TypedArrays
open Objects.TypedArrays.Transfer (End Context Frame Ops)
open TypedSequencePlans (Eventually together eventual_iff)
open DataViewFlow (Trace)
variable {S A B : Type} {port : Port S} {ops : Ops S} {ctx : Context}
  {h : Heap S} {z : End S} {frame : Frame} {n : Nat} {result : A}
open TypedArrayFamily (Visits Factory)
open TypedSequencePlans (Grid grid_iff)

theorem each {all : List A → Prop} {good : A → Prop}
    (nil : all []) (cons : ∀ x xs, all (x::xs) ↔ good x ∧ all xs)
    (xs : List A) : all xs ↔ ∀ x ∈ xs, good x := by
  induction xs with
  | nil => exact ⟨fun _ _ no => (nomatch no),fun _ => nil⟩
  | cons x xs ih =>
    rw [cons,ih]
    constructor
    · rintro ⟨head,tail⟩ y inside
      cases inside with
      | head => exact head
      | tail _ mem => exact tail _ mem
    · intro hit; exact ⟨hit _ (.head _),fun y m => hit y (.tail x m)⟩

def ready (step : Nat → Code Unit Unit) :=
  Eventually fun bound => Trace (step bound) () () ()

theorem series {step : Nat → A → Code Unit Unit} {xs : List A} :
    ready (fun n => Flow.Series.compile (step n) xs) ↔
      ∀ x ∈ xs, ready (fun n => step n x) :=
  (eventual_iff fun _ => TypedArrayVisits.each).trans together

def Table (step : Nat → Factory → Element → Code Unit Unit)
    (side : Factory → Element → Prop) (fs : List Factory) (kinds : List Element) :=
  Grid step (fun _ _ => ()) side fs kinds

theorem table {step : Nat → Factory → Element → Code Unit Unit}
    {side good : Factory → Element → Prop} {fs : List Factory} {kinds : List Element}
    (one : ∀ f e, (ready (fun n => step n f e) ∧ side f e) ↔ good f e) :
    Table step side fs kinds ↔ ∀ f ∈ fs, Visits (good f) kinds := grid_iff one

theorem paired {run : Nat → A → Code Unit Unit} {side good : A → Prop}
    {xs : List A}
    (one : ∀ x, (ready (fun n => run n x) ∧ side x) ↔ good x) :
    (ready (fun n => Flow.Series.compile (run n) xs) ∧ ∀ x ∈ xs, side x) ↔
      ∀ x ∈ xs, good x := by
  rw [series]
  constructor
  · rintro ⟨runs,extra⟩ x m; exact (one x).mp ⟨runs x m,extra x m⟩
  · intro ok
    exact ⟨fun x m => ((one x).mpr (ok x m)).1,fun x m => ((one x).mpr (ok x m)).2⟩

end JsProof.Test262.TypedTransferPlans
