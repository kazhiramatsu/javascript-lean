import FlowTypedWindowLookup
import FlowTypedCallbackInit
import FlowTypedRangeFile

/-! One prepared byte image per endianness and receiver is shared
across all rows. The ordered trace and the quantified obligations are
split only at the boundary of a factory visit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowComposition
open TypedWindow
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
open TypedFill (Initialized initialized_iff)
open TypedRangeComposition (sequence_iff present present_iff)
variable {X : Type} {xs : List X}
  {step : Element → Factory → X → Code Unit Unit}
  {side goal : Element → Factory → Bool → Bytes → X → Prop}

def Tests (a : Input) (xs : List X)
    (side : Element → Factory → Bool → Bytes → X → Prop) (e : Element) (f : Factory) :=
  ∀ le, ∃ mem, Initialized a.sample e f le mem ∧ ∀ x ∈ xs, side e f le mem x

def Suite (a : Input) (xs : List X) (goal : Element → Factory → Bool → Bytes → X → Prop)
    (e : Element) (f : Factory) :=
  ∀ le, ∃ mem, TypedArrayIndex.Prepared a.sample e f le mem ∧
    TypedRange.Sequence (goal e f le mem) xs

theorem suite_iff (one : ∀ e f le mem x,
    (Trace (step e f x) () () () ∧ side e f le mem x) ↔ goal e f le mem x) :
    (Trace (Flow.Series.compile (step e f) xs) () () () ∧ Tests a xs side e f) ↔
      Suite a xs goal e f := by
  rw [TypedArrayVisits.each]
  constructor
  · rintro ⟨run,checks⟩ le
    obtain ⟨mem,prepared,rows⟩ := checks le
    exact ⟨mem,initialized_iff.mp prepared,
      sequence_iff.mpr fun x j => (one e f le mem x).mp ⟨run x j,rows x j⟩⟩
  · intro ok
    refine ⟨?_,?_⟩
    · obtain ⟨mem,_,rows⟩ := ok false
      exact fun x j => ((one e f false mem x).mpr (sequence_iff.mp rows x j)).1
    · intro le
      obtain ⟨mem,prepared,rows⟩ := ok le
      exact ⟨mem,initialized_iff.mpr prepared,fun x j =>
        ((one e f le mem x).mpr (sequence_iff.mp rows x j)).2⟩

def Sheet (a : Input) (xs : List X)
    (step : Element → Factory → X → Code Unit Unit)
    (side : Element → Factory → Bool → Bytes → X → Prop) :=
  Trace (present xs) () () () ∧
    Across a.family (fun e f => Flow.Series.compile (step e f) xs) (Tests a xs side)

theorem sheet_iff (one : ∀ e f le mem x,
    (Trace (step e f x) () () () ∧ side e f le mem x) ↔ goal e f le mem x) :
    Sheet a xs step side ↔ xs ≠ [] ∧ Roster a.family (Suite a xs goal) :=
  and_congr present_iff (across_iff fun _ _ => suite_iff one)

end JsProof.Test262.TypedWindowComposition
