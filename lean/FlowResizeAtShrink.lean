import FlowResizeAtHeap

/-! A successful shrink query must have taken the indexed branch.
Returning undefined without reading the newly missing key is
insufficient, even though the result value would agree. -/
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

def prepare (c : Shrink) (le : Bool) (e : Element) : Code Unit Unit :=
  let v := c.region.view e
  let n := c.initial * e.bytes
  require (v.offset % e.bytes = 0 ∧ v.offset ≤ n ∧ v.endOffset n ≤ n) <|
    snapshot e le (IteratorStable.empty c.initial) (c.block e)

theorem prepared : Trace (prepare c le e) () () () ↔
    ((c.region.view e).offset % e.bytes = 0 ∧ (c.region.view e).Fits (c.initial * e.bytes)) ∧
    Image e le (IteratorStable.empty c.initial) (c.block e) := by
  rw [prepare,required,snapshot_iff]
  exact Iff.rfl

def change (c : Shrink) (e : Element) : Code Unit Unit :=
  (recorded root (primitive c.edit (.object argument))
    (.normal (.primitive (.number c.relative))) (update root)).bind fun _ =>
      resize (c.block e) c.bytes

theorem changed : Trace (change c e) () () () ↔
    Objects.Conversion.Exotic.Converts c.edit.methods Symbols.Constant.toPrimitive.id root
      (some .number) (.object argument) (.normal (.primitive (.number c.relative)),update root) ∧
    Objects.DataViews.toIndex (.ofNat c.bytes) = .ok c.bytes ∧
    Objects.Resizable.Resize 0 (c.block e) c.bytes true (true,(c.context le e).after) := by
  rw [change,followed,recorded_iff,primitive_iff,resize_iff]
  exact Iff.rfl

def lost (c : Shrink) (le : Bool) (e : Element) : Code Unit Unit :=
  let a := c.context le e
  fetch (index c.initial (truncate c.relative)) fun k =>
    require (k < c.initial ∧ a.size (update root) ≤ k) <|
      recorded (update root) (get a owner (indexKey k)) (.normal .undef) (update root)

theorem lost_iff : Trace (lost c le e) () () () ↔
    ∃ k, index c.initial (truncate c.relative) = some k ∧ k < c.initial ∧
      (c.context le e).size (update root) ≤ k ∧
      (c.context le e).ops.get (update root) owner (indexKey k) =
        some (.normal .undef,update root) := by
  rw [lost,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨k,hit,ok⟩
    obtain ⟨⟨lt,missing⟩,ran⟩ := require_iff.mp ok
    have got := recorded_iff.mp (Flow.VM.execution_iff.mpr ran)
    exact ⟨k,hit,lt,missing,(get_eq ..).symm.trans (Flow.Linear.trace_iff.mp got)⟩
  · rintro ⟨k,hit,lt,missing,got⟩
    exact ⟨k,hit,require_iff.mpr ⟨⟨lt,missing⟩,Flow.VM.execution_iff.mp
      (recorded_iff.mpr (Flow.Linear.trace_iff.mpr ((get_eq ..).trans got)))⟩⟩

end JsProof.Test262.ResizeAt
