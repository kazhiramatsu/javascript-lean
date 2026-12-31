import Test262SmTypedShadowHeap
import Test262SmTypedPoisonBufferTrap

/-!
Resolve the symbol alias on the masked receiver. Obtain the other realm's next method from the iterator of Array.prototype. The write creates an own method on the local iterator and preserves its receiver and original cursor. Iterator method IDs are independent of the typed view IDs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShadow
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Classified fetch)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSet (config live built)
open SmTypedSeries (view cell)
open SmTypedDense (blank)
open TypedSetGate.Id (typedSrc)
open IteratorObjects (nextKey)
open Objects.Iteration

open TypedArrays.Iter (Extends)
open TypedArrayProperties (prototypeCell)

def iteratorId := targetId + 1
def rewritten (m : Mask) :=
  graph m (shadow m) holder (iterator.put nextKey (.fresh (.object 13)))

def state (m : Mask) (foreign : Bool) : Store :=
  if foreign then rewritten m else after m

def entry (foreign : Bool) := if foreign then 13 else 10

def Next (foreign : Bool) (h : Store) :=
  ∀ call : Calls Unit, Get call h iteratorId nextKey (.object iteratorId) 2
    (.normal (.object (entry foreign)),h)

structure Replaced (m : Mask) : Prop where
  array : ∀ call : Calls Unit, Get call (after m) 11 iterSlot (.object 11) 1
    (.normal (.object 15),after m)
  peer : (after m).node 14 = some remote
  foreign : ∀ call : Calls Unit, Get call (after m) 14 nextKey (.object 14) 2
    (.normal (.object 13),after m)
  ownRealm : Next false (after m)
  assigned : ∀ call : Calls Unit, Objects.set call (after m) iteratorId nextKey
    (.object 13) (.object iteratorId) 2 = some (.normal true,rewritten m)
  replaced : Next true (rewritten m)

theorem replaced (m : Mask) : Replaced m :=
  ⟨fun _ => get_iff.mpr rfl,rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,
    fun _ => rfl,fun _ => get_iff.mpr rfl⟩

theorem next (m : Mask) (foreign : Bool) (h : Store)
    (kept : Extends (state m foreign) h) : Next foreign h := by
  intro call
  cases foreign with
  | true =>
    exact ⟨_,.own (d:=.fresh (.object 13))
      (kept _ (iterator.put nextKey (.fresh (.object 13))) rfl) rfl,.data⟩
  | false =>
    exact ⟨_,.parent (kept _ iterator rfl) rfl rfl
      (.own (d:=.data (.object 10) true false true) (kept _ (iterProto 10) rfl) rfl),.data⟩

def active (m : Mask) (foreign : Bool) : Indexed.World Unit :=
  Indexed.start (state m foreign) targetId .value

structure Ready (m : Mask) (foreign : Bool) (n : Nat) : Prop where
  made : SmTypedSet.Built .int8 n
  defined : Defined m targetId (after m)
  prototypeAlias : prototypeCell .iterator = prototypeCell (.named "values")
  opens : TypedRange.Lookup (TypedIterCore.method .value).key (TypedIterCore.method .value)
    (config .int8 n) (live .int8 n)
  method : ∀ call : Calls Unit, Get call (after m) targetId iterSlot target 3
    (.normal (.object iterId),after m)
  selected : (after m).node iterId = some (fn 7 "values" 0)
  cross : foreign = true → Replaced m
  own : (state m foreign).node targetId = some (shadow m)
  brand : IteratorObjects.accepts iteratorId (.object iteratorId) = true

theorem ready (m : Mask) (foreign : Bool) (small : n ≤ 4096) : Ready m foreign n :=
  ⟨built _ small,defined _,TypedArrayProperties.iterator_alias,TypedIterCore.lookup _ _ _,
    fun _ => get_iff.mpr rfl,rfl,fun _ => replaced _,by cases foreign <;> rfl,rfl⟩

end JsProof.Test262.SmTypedShadow
