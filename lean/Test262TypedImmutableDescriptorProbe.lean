import Test262TypedImmutableDescriptorCells
import Test262TypedImmutableIndex
import Test262TypedArrayDeleteRemove
import ObjectTypedOwnKeys

/-!
The property helper consults the descriptor, tests enumeration, then
attempts an assignment and a deletion. Its Script is parsed independently
of the test. Neither probe can alter the locked element, so its final
read is the original byte-decoded value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Assign (indexKey)
open KeyedTable.Read (take text Reader)
open TypedCallback.Read (binding finish)
open TypedImmutableGate.Read (construct compare onlyImmutable)

open TypedArrays.Keys (plan position)
open TypedImmutableIndex (descriptor)

def Flags.data (f : Flags) (value : V) : Descriptor :=
  .data value f.writable f.enumerable f.configurable

structure Probe (locked : Protection) (a : Snapshot) (i : Nat) (x y : Datum) (f : Flags) : Prop where
  route : Classified (indexKey i) (.numeric (.ofNat i))
  valid : Valid a.record (.ofNat i) i
  attributes : f = ⟨false,true,false⟩
  own : ∀ (S : Type) (h : Heap S), TypedImmutableIndex.own locked a h (indexKey i) =
    some (some (f.data (.primitive x)))
  read : ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call a h (indexKey i) (.object a.record.id) fuel =
      some (.normal (.primitive x),h)
  enumerated : position (plan a.record {}).expand i = some (indexKey i)
  candidate : Smaller x y
  refused : ∀ (S : Type) (h : Heap S) (hook : TypedArrayWrite.Primitive S) (call : Calls S),
    TypedImmutableIndex.send locked hook call (fromView a) (fromHeap a h) 1 a.record.id
      (indexKey i) (.primitive y) (.object a.record.id) = some (.normal false,fromHeap a h)
  retained : ∀ h, TypedArrayDelete.removeAt (descriptor locked a) h (indexKey i) = some (false,h)

variable {e : Element} {le : Bool} {xs : Column} {w : World} {i : Nat} {c : Cell}

def view (w : World) (e : Element) (n : Nat) (le : Bool) : Snapshot :=
  ⟨full e n 1,le,w.bytes⟩

theorem probe (ready : Prepared e le xs w) (value : atIndex xs i = some (scalar e c.number))
    (small : i < 10) (ok : Good c e) :
    Probe w.locked (view w e xs.length le) i (scalar e c.number) (scalar e (c.number-1)) c.flags := by
  let a := view w e xs.length le
  have inside := TypedArrayIndex.in_range.mp ⟨_,value⟩
  have size : a.record.length = some xs.length := TypedImmutableGate.length ..
  have k := TypedSearch.key_proof small
  have valid := k.valid _ _ size inside
  have lock : w.locked a.record.view.buffer = true := ready.protectedBytes
  have data : a.value i = .primitive (scalar e c.number) := by
    let h : Heap Unit := ⟨[],()⟩
    let call : Calls Unit := fun _ _ _ h => (.typeError,h)
    have seen := (TypedArrayIndex.present (a:=a) k.canonical valid h 0).2.2 call (.object a.record.id)
    have result := seen.symm.trans (ready.indexed i _ value Unit call h 0)
    exact Objects.Completion.normal.inj (Prod.mk.inj (Option.some.inj result)).1
  have own := TypedImmutableIndex.present (a:=a) lock valid
  rw [data] at own
  refine ⟨k.canonical,valid,ok.expected,?_,ready.indexed i _ value,?_,ok.smaller,?_,?_⟩
  · intro S h
    rw [TypedImmutableIndex.own_numeric _ _ _ k.canonical,ok.expected]
    exact congrArg some own
  · rw [TypedArrays.Keys.active size]
    exact TypedArrays.Keys.inside inside 0 _
      |>.trans (by rw [Nat.zero_add])
  · intro S h hook call
    exact TypedImmutableIndex.blocked .here k.canonical lock _ _ _ _
  · intro h
    rw [TypedArrayDelete.removeAt,k.canonical.run]
    dsimp only [Bind.bind,Option.bind]
    change some ((descriptor w.locked a _).isNone,h) = _
    rw [own];rfl
end JsProof.Test262.TypedImmutableDescriptor
