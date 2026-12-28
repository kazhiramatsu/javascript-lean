import Test262AsyncIteratorObserveBag

/-!
Only the number-valued observer can produce a valueOf closure.
Capture its primitive slot and require the original receiver, no
arguments, and separate log entries for the getter and the call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey World Ready Route)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

def valueLabel (label : Text) := fieldLabel label (ascii "length")

def observe (label : Text) (id : Nat) (self : V) (args : List V) (h : Memory) :
    Option Response := do
  let (owner,_) ← h.extra.wrapped
  guard (decide (id = primitiveGetter ∧ self = .object owner ∧ args = []))
  let t ← event h "get" (valueLabel label) Conversion.valueOfKey
  let (fn,u) := t.allocate plain
  return (.normal (.object fn),u)

def invoke (label : Text) (h : Memory) (fn receiver : V) (args : List V) : Option Response := do
  let (owner,v) ← h.extra.wrapped
  guard (decide (receiver = .object owner ∧ args = []))
  let .object f := fn | none
  guard (decide (f+1 = h.nodes.length))
  return (.normal v,← event h "call" (valueLabel label) Conversion.valueOfKey)

def operations (label : Text) : Conversion.Operations State where
  get h i k := Objects.get (fun fn v xs t => orFail t (observe label fn v xs t))
    h i k (.object i) h.nodes.length
  callable h
    | .object i => decide (i+1 = h.nodes.length)
    | _ => false
  call := invoke label

def extract (label : Text) (h : Memory) (v : V) :=
  Conversion.Exotic.run (operations label) Symbols.Constant.toPrimitive.id h (some .number) v

def toLength (label : Text) (h : Memory) (v : V) : Option (Nat × Memory) := do
  let (.normal x,z) ← extract label h v | none
  match x with
  | .primitive (.number n) => return (ArraySearch.toLength (ArraySearch.truncate n),z)
  | .primitive .undef | .primitive .null => return (0,z)
  | _ => none

theorem observed_get {label id self args h fn z}
    (ok : observe label id self args h = some (.normal (.object fn),z)) :
    ∃ owner v t, h.extra.wrapped = some (owner,v) ∧ id = primitiveGetter ∧
      self = .object owner ∧ args = [] ∧
      event h "get" (valueLabel label) Conversion.valueOfKey = some t ∧
      t.node fn = none ∧ z.node fn = some plain := by
  obtain ⟨⟨o,v⟩,slot,ok⟩ := unpack ok
  obtain ⟨_,matchSlot,ok⟩ := unpack ok
  obtain ⟨t,emit,ok⟩ := unpack ok
  cases ok
  obtain ⟨method,self,args⟩ := of_decide_eq_true (guarded matchSlot)
  exact ⟨o,v,t,slot,method,self,args,emit,t.allocate_fresh plain,t.node_allocate plain⟩

theorem observed_call {label h fn self args v z}
    (ok : invoke label h fn self args = some (.normal v,z)) :
    ∃ owner, h.extra.wrapped = some (owner,v) ∧ self = .object owner ∧ args = [] ∧
      event h "call" (valueLabel label) Conversion.valueOfKey = some z := by
  obtain ⟨⟨o,x⟩,slot,ok⟩ := unpack ok
  obtain ⟨_,matchSlot,ok⟩ := unpack ok
  cases fn with
  | object f =>
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨_,emit,ok⟩ := unpack ok
    cases ok
    obtain ⟨self,args⟩ := of_decide_eq_true (guarded matchSlot)
    exact ⟨_,slot,self,args,emit⟩
  | _ => cases ok

theorem converted {label h v n z} (ok : toLength label h v = some (n,z)) :
    n ≤ ArraySearch.limit ∧ ∃ x,
      Conversion.Exotic.Converts (operations label) Symbols.Constant.toPrimitive.id
        h (some .number) v (.normal x,z) ∧ Conversion.IsPrimitive x := by
  obtain ⟨⟨out,u⟩,got,ok⟩ := unpack ok
  cases out with
  | normal x =>
    have proof := Conversion.Exotic.run_iff.mp got
    cases x with
    | primitive d =>
      cases d with
      | number => cases ok;exact ⟨ArraySearch.length_bounded _,_,proof,proof.primitive⟩
      | undef | null => cases ok;exact ⟨Nat.zero_le _,_,proof,proof.primitive⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

theorem primitiveLength (label : Text) (h : Memory) {n : Nat} (small : n ≤ ArraySearch.limit) :
    toLength label h (ArrayFrom.index n) = some (n,h) := by
  change some (ArraySearch.toLength (ArraySearch.truncate (.ofNat n)),h) = _
  rw [ArraySearch.length_nat small]
end JsProof.Test262.AsyncIteratorObserve
