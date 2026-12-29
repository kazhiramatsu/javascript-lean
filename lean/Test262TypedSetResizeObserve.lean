import Test262TypedSetResizeLoop
import Test262IteratorResizeEditCompare

/-!
Compare the optional typed receiver and a fresh view of the full
block, after either the last Set or rejection at the range check.
The helper writes [0, 2, 4, 6] through actual codecs at entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent span written Fill)
open IteratorResizeCallback (cells)
open KeyedTable.Read (take text Reader)
open IteratorResize.Read (nat width loop)
open IteratorResizeCallback.Read (items compare)
open Assign (lengthKey indexKey)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion)
open DataViews (Bytes zeros)
open TypedArrays (SetRead)
open TypedArrays.Transfer (Phase Status Frame Context Ops Info)
open TypedArrays.Transfer (action Action choose branded inspect)
open TypedArrays.Species (big)
open ArraySearch (toLength truncate)
open IteratorResizeEdit (equal Equal matched)

def entire : Region := ⟨0,none⟩

def checkView (r : Region) (s : Buffer) (big : Bool) : Option (List Datum) → Bool
  | none => true
  | some xs => decide (r.endPos ≤ s.size) && equal s r big xs

def View (r : Region) (e : Element) (le : Bool) (b : Block) : Option (List Datum) → Prop
  | none => True
  | some xs => (r.record e b).outOfBounds = false ∧ Equal r e le b xs

def Call.compare (p : Call) (big : Bool) :=
  checkView p.region p.final big p.view && equal p.final entire big p.whole

def Call.check (indexed : Bool) (p : Call) :=
  decide (p.trigger.isSome = indexed ∧ p.region.endPos ≤ 4 ∧ p.count ≤ 8 ∧ p.after ≤ 8 ∧
    p.range = p.rejected) && p.compare false && p.compare true

structure Execution (p : Call) (indexed : Bool) (e : Element) (le : Bool)
    (data : Bytes) (t : Block) : Prop where
  shape : p.trigger.isSome = indexed
  initialized : Fill e le 4 4 zeros data
  allocated : (p.region.view e).offset % e.bytes = 0 ∧ (p.region.view e).Fits (4*e.bytes)
  count : (p.region.record e (extent e 4 data)).length = some p.limit
  outcome : p.range = p.rejected
  execution : Runs p e le (extent e 4 data) 0 .start t p.steps p.phase p.status
  final : Image e le p.final t
  observed : View p.region e le t p.view
  fresh : (entire.view e).offset % e.bytes = 0 ∧ (entire.view e).Fits t.size
  compared : Equal entire e le t p.whole

def Ran (p : Call) (indexed : Bool) (le : Bool) (e : Element) :=
  ∃ data t, Execution p indexed e le data t

theorem shown {s : Buffer} {e : Element} {le : Bool} {b : Block} {r : Region}
    {view : Option (List Datum)} (image : Image e le s b)
    (ok : checkView r s (format e).big view = true) : View r e le b view := by
  cases view with
  | none => trivial
  | some _ =>
    obtain ⟨fit,values⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨(IteratorResize.bounds image).mpr (of_decide_eq_true fit),matched image values⟩

theorem called {p : Call} {indexed : Bool} (ok : p.check indexed = true)
    (le : Bool) (e : Element) : Ran p indexed le e := by
  rw [Call.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨shape,allocated,count,size,outcome⟩,num⟩,big⟩ := ok
  have check : p.compare (format e).big = true := by
    cases (format e).big
    · exact num
    · exact big
  obtain ⟨view,full⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨data,init⟩ := IteratorResize.fill e le (by decide : 4 ≤ 6) (Nat.le_refl 4) zeros
  have before := init.image (by decide)
  obtain ⟨t,flow,post⟩ := execute before allocated size count
  refine ⟨data,t,shape,init,IteratorResize.construct allocated e,?_,outcome,
    flow,post,shown post view,?_,matched post full⟩
  · rw [IteratorResize.measured before,Call.limit,cells,Region.length,ite_eq_left
      (show p.region.endPos ≤ (written 4).size from allocated)];rfl
  · rw [post.size]
    exact IteratorResize.construct (show entire.endPos ≤ p.final.size from Nat.zero_le _) e
end JsProof.Test262.TypedSetResize
