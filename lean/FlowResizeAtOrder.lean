import FlowResizeAtShrink

/-! In both call forms keep the entry read, conversion, resize
and forced read at the selected index, and require the complete
invocation to reach precisely the updated heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAt
open IteratorResizeCallback (Memory concrete)
open IteratorResize (Buffer Region Image owner)
open IteratorSearch (Edit argument start closure update inert)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open GeneratorMeta (V)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate)
open Objects.Assign (lengthKey indexKey)
open Values (Datum Number)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s : Buffer} {r : Region} {b : Block}
  {h t : Memory} {i n : Nat} {v : V} {x : Number}
open IteratorAt (Context plain Shrink)
open IteratorRegrow (Views)
open IteratorResizeCallback (cells normalize emitted)
open TypedArrayResize (format)
open Objects.TypedArrays.Relative (CheckedAt)
open Objects.ArrayRange (index)
variable {a : Context} {vs : Views} {c : Shrink} {result : Objects.Completion V}
open TypedArrayFactoryComposition (required followed)
open TypedCtorNewComposition (expect expect_iff)
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
open TypedCtorNewComposition (executeAt executeAt_iff)
open ResizeStable (validate validate_iff)

def array (c : Shrink) (le : Bool) (e : Element) : Code Unit Unit :=
  let a := c.context le e
  (prepare c le e).bind fun _ =>
    require (a.size root = c.initial) <|
      (change c e).bind fun _ =>
        (lost c le e).bind fun _ =>
          recorded root (borrowed a (.object argument)) (.normal (.primitive c.wanted)) (update root)

theorem array_iff : Trace (array c le e) () () () ↔ IteratorAt.Ordered c le e := by
  rw [array,followed,prepared,required,followed,changed (le:=le),followed,lost_iff,
    recorded_iff,borrowed_iff]
  exact ⟨fun ⟨⟨setup,image⟩,n,⟨conv,idx,shrunk⟩,where_,ok⟩ =>
    ⟨setup,image,n,conv,idx,shrunk,where_,ok⟩,
    fun x => ⟨⟨x.setup,x.image⟩,x.captured,⟨x.converted,x.index,x.resized⟩,x.branch,x.result⟩⟩

def typed (c : Shrink) (le : Bool) (e : Element) : Code Unit Unit :=
  let w := c.region.record e (c.block e)
  (prepare c le e).bind fun _ =>
    (TypedRangeComposition.member "at" TypedRABAt.slot e).bind fun _ =>
      (executeAt (validate w) () (.normal w) ()).bind fun _ =>
        require (w.length = some c.initial) <|
          (change c e).bind fun _ =>
            (lost c le e).bind fun _ =>
              (recorded root (direct (c.context le e) w.length (.object argument))
                (.normal .undef) (update root)).bind fun _ =>
                  expect (normalize .undef = some c.wanted)

theorem typed_iff : Trace (typed c le e) () () () ↔ TypedRABAt.Ordered c le e := by
  rw [typed,followed,prepared,followed,followed,executeAt_iff,validate_iff,required,
    followed,changed (le:=le),followed,lost_iff,followed,recorded_iff,direct_iff,expect_iff]
  constructor
  · rintro ⟨⟨setup,image⟩,lookup,valid,n,⟨conv,idx,shrunk⟩,atKey,ok,seen⟩
    have linked := linked_iff.mpr (TypedRABAt.dispatch c.region e (c.block e))
    exact ⟨setup,image,linked_iff.mp ⟨lookup,linked.2⟩,⟨valid,n⟩,conv,idx,shrunk,atKey,ok,seen⟩
  · intro x
    exact ⟨⟨x.setup,x.image⟩,(linked_iff.mpr x.lookup).1,x.validatedEntry.1,x.validatedEntry.2,
      ⟨x.converted,x.index,x.resized⟩,x.branch,x.call,x.helper⟩

def batch (step : Shrink → Bool → Element → Code Unit Unit)
    (le enabled : Bool) (xs : List Shrink) :=
  Flow.Series.compile
    (fun c => Flow.Series.compile (step c le) (ForOf.Resize.constructors enabled)) xs

theorem batch_iff {step : Shrink → Bool → Element → Code Unit Unit} {xs : List Shrink}
    {success : Shrink → Bool → Element → Prop}
    (eq : ∀ {c le e}, Trace (step c le e) () () () ↔ success c le e) :
    (∀ le enabled, Trace (batch step le enabled xs) () () ()) ↔
    ∀ c ∈ xs, ∀ le enabled, TypedArrayFamily.Visits (success c le) (ForOf.Resize.constructors enabled) := by
  constructor
  · intro run c mem le enabled
    exact TypedArrayFamily.visits_iff.mpr fun _ hit =>
      eq.mp (TypedArrayVisits.each.mp (TypedArrayVisits.each.mp (run le enabled) c mem) _ hit)
  · intro old le enabled
    exact TypedArrayVisits.each.mpr fun c mem => TypedArrayVisits.each.mpr fun _ hit =>
      eq.mpr (TypedArrayFamily.visits_iff.mp (old c mem le enabled) _ hit)

end JsProof.Test262.ResizeAt
