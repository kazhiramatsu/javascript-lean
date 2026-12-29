import Test262TypedImmutableCreateRealm

/-!
Derive the exact pending constructor result from the existing static
TypedArray machine. The iterable prefix fetches only the first value,
and consumes neither the terminal value nor the spare result.
Array-like lookup stops after reading length and constructing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrays.Immutable.Machine (Pending Reaches pause)
open TypedArrays.Static (Ops Context Route Frame)
open TypedArrays.Species (number)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)

open TypedArrays.Immutable.Machine (reached)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1000000

def arguments (n : Nat) : List V := [number n]
def one : Pending State :=
  ⟨.like 6 1,.object 3,point {events:=[.iterator,.length,.construct (arguments 1)]}⟩
def pair : Pending State :=
  ⟨.dense [.object 21,.object 22],.object 3,point {events:=[.construct (arguments 2)]}⟩
def exhausted (d : IteratorData) : Pending State :=
  let events := [Event.iterator,.opened,.capture,.next d.first.message,.done false,
    .value d.first.value,.next d.final.message,.done true,.construct (arguments 1)]
  ⟨.dense [.primitive (.text d.first.value)],.object 3,point ⟨events,[(18,d.spare)]⟩⟩

def clear (h : Memory) := {h with extra:={h.extra with events:=[]}}

theorem cleared : clear one.heap = point {} := rfl

theorem items (w : World) (e : Element) (d : IteratorData) :
    Reaches ofItems (operations d w e) (point {}) .start pair :=
  reached (n:=3) rfl

theorem like (w : World) (e : Element) (d : IteratorData) :
    Reaches (via 6) (operations d w e) (point {}) .start one :=
  reached (n:=5) rfl

theorem drained (w : World) (e : Element) (d : IteratorData) :
    Reaches (via 7) (operations d w e) (clear one.heap) .start (exhausted d) :=
  reached (n:=8) rfl
end JsProof.Test262.TypedImmutableCreate
