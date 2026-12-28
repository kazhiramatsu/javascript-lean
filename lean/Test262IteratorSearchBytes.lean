import Test262IteratorSearchRun

/-!
Bind the projected plan to actual SetRead effects, a successful
unshared resize and concrete byte images for both endiannesses.
The first call leaves the entire start heap intact. The second
search receives the same length but reads the resized block.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

structure Physical (c : Case) (e : Element) (le : Bool) (before after : Block)
    (left right : Trail State) : Prop where
  bounds : Ready c
  alignment : (c.region.view e).offset % e.bytes = 0 ∧
    (c.region.view e).Fits (c.size*e.bytes)
  helper : ∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n)
  initialized : IteratorStable.Changed e le (IteratorStable.empty c.size)
    (extent e c.size zeros) (.fill c.write) before
  content : Image e le c.buffer before
  length : (c.ops (format e).big).get start owner lengthKey =
    some (.normal (ArrayFrom.index ((c.region.record e before).length.getD 0)),start)
  first : Searched c e le false before left
  ordered : Conversion.Exotic.Converts c.change.methods Symbols.Constant.toPrimitive.id left.heap
    (some .number) (.object argument) (.normal (.primitive (.number c.change.value)),update left.heap)
  resized : Resizable.Resize 0 before (c.change.size*e.bytes) true (true,after)
  retained : Image e le (c.buffer.after c.change.size) after
  last : Searched c e le true after right

def Complete (c : Case) (le : Bool) (e : Element) :=
  ∃ before after left right, Physical c e le before after left right

variable {c : Case} {e : Element} {le : Bool} {before after : Block} {left right : Trail State}

theorem complete (ok : c.check = true) (le : Bool) (e : Element) : Complete c le e := by
  have ready := (tested ok false false).1
  have initialView : c.region.endPos ≤ c.size := by
    rw [Case.region,view]
    cases c.fixed <;> simp only [Region.endPos,Bool.false_eq_true,ite_false,
      ite_true,Option.getD_none,Option.getD_some,Nat.zero_add,Nat.le_refl,Nat.zero_le]
  obtain ⟨before,init,image⟩ := IteratorStable.change (m:=.fill c.write)
    (IteratorStable.empty_image e le ready.small) ready.write
  obtain ⟨left,first⟩ := searched (c:=c) (last:=false) ok image
  obtain ⟨after,resized,newImage⟩ := image.change ready.fits
  obtain ⟨right,last⟩ := searched (c:=c) (last:=true) ok newImage
  refine ⟨before,after,left,right,ready,IteratorResize.construct initialView e,
    IteratorLocate.helper_kind e,init,image,?_,first,?_,resized,newImage,last⟩
  · change Image e le c.buffer before at image
    rw [IteratorResizeCallback.length_read image,c.length]
    exact measured ..
  · rw [first.heap]
    exact valueOf c.change

theorem Physical.chain (ok : Physical c e le before after left right) :
    (c.ops (format e).big).get left.heap owner lengthKey =
      some (.normal (ArrayFrom.index c.size),left.heap) ∧
    Searches (c.ops (format e).big) left.heap (c.request (format e).big true) right ∧
    right.heap = update left.heap := by
  rw [ok.first.heap]
  exact ⟨measured ..,ok.last.execution,ok.last.heap⟩

theorem Physical.extents (ok : Physical c e le before after left right) :
    before.size = c.size*e.bytes ∧ after.size = c.change.size*e.bytes ∧
    (c.region.record e before).length.getD 0 = c.size ∧
    (c.region.record e after).length.getD 0 = cells c.region (c.buffer.after c.change.size) := by
  rw [ok.content.size,c.size_preserved,IteratorResizeCallback.length_read ok.content,
    c.length,IteratorResizeCallback.length_read ok.retained]
  exact ⟨rfl,ok.retained.size,rfl,rfl⟩
end JsProof.Test262.IteratorSearch
