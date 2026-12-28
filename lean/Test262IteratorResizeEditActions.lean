import Test262IteratorResizeEditTrail

/-!
The generic ArrayRange interpreter preserves the physical image
through each accepted move, write and swap. In particular an exchange
looks up both cells first and performs two ordered stores.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


theorem probeOk (r : Region) (big : Bool) (h : Memory) (i k : Nat) :
    Preserves r big h (ArrayEdit.probe (ops r big).edit h i k) := by
  unfold ArrayEdit.probe ArraySearch.probe
  dsimp only
  refine Preserves.thenDo (Preserves.read (existsAt r big h i (indexKey k))) ?_
  intro hit t
  cases hit with
  | false => exact Preserves.returned none
  | true =>
    change Preserves r big t (ArraySearch.read (base r big) t i (indexKey k))
    unfold ArraySearch.read
    intro v z ok
    obtain ⟨⟨status,u⟩,run,result⟩ := Assign.map_some ok
    cases status with
    | normal v =>
      cases result
      exact Preserves.read (r:=r) (big:=big) (h:=t) (fetch r big t i (indexKey k)) run
    | _ => cases result

theorem editOk (r : Region) (big : Bool) (h : Memory) (job : ArrayEdit.Action) :
    Preserves r big h (job.perform (ops r big).edit h) := by
  cases job with
  | put i k v => exact putOk r big h i (indexKey k) v
  | resize i n => exact putOk r big h i lengthKey (ArrayCallback.indexValue n)
  | erase => exact Preserves.reject (α:=Unit)
  | copy i dest k j =>
    rw [ArrayEdit.Action.perform]
    refine Preserves.thenDo (probeOk r big h i k) ?_
    intro slot t
    cases slot with
    | none => exact Preserves.returned ()
    | some => exact Preserves.reject (α:=Unit)
  | move i k j =>
    rw [ArrayEdit.Action.perform]
    refine Preserves.thenDo (probeOk r big h i k) ?_
    intro slot t
    cases slot with
    | none => exact Preserves.reject (α:=Unit)
    | some x => exact putOk r big t i (indexKey j) x

theorem pairOk (r : Region) (big : Bool) (h : Memory) (i lo hi : Nat) (x y : Option V) :
    Preserves r big h (ArrayRange.writePair (ops r big).edit h i lo hi x y) := by
  cases x with
  | none =>
    cases y with
    | none => exact Preserves.returned ()
    | some v =>
      rw [ArrayRange.writePair]
      refine Preserves.thenDo (putOk r big h i (indexKey lo) v) ?_
      intro _ _
      exact Preserves.reject (α:=Unit)
  | some u =>
    cases y with
    | none => exact Preserves.reject (α:=Unit)
    | some v =>
      rw [ArrayRange.writePair]
      refine Preserves.thenDo (putOk r big h i (indexKey lo) v) ?_
      exact fun _ t => putOk r big t i (indexKey hi) u

theorem actionOk (r : Region) (big : Bool) (h : Memory) (job : ArrayRange.Action) :
    Preserves r big h (job.perform (ops r big) h) := by
  cases job with
  | edit a => exact editOk r big h a
  | exchange i lo hi =>
    rw [ArrayRange.Action.perform,ArrayRange.exchange]
    refine Preserves.thenDo (probeOk r big h i lo) ?_
    intro left t
    refine Preserves.thenDo (probeOk r big t i hi) ?_
    exact fun right u => pairOk r big u i lo hi left right
  | dense i dest k j =>
    rw [ArrayRange.Action.perform]
    refine Preserves.thenDo (Preserves.read (fetch r big h i (indexKey k))) ?_
    intro _ _
    exact Preserves.reject (α:=Unit)
  | create => exact Preserves.reject (α:=Unit)

theorem sequence {r big h jobs t}
    (ok : ArrayRange.Steps (ops r big) h jobs (.normal (),t)) : Changes r big h t := by
  induction jobs generalizing h with
  | nil => cases ok;exact .same
  | cons job jobs ih =>
    cases ok with
    | more one rest => exact (actionOk r big h job one).compose (ih rest)
end JsProof.Test262.IteratorResizeEdit
