import Test262ArrayConcatCreateCall

/-!
Model propertyHelper's assignment, restoration and deletion. Its
configurability test checks absence of the own slot. An ordinary Get
after deletion reaches the inherited value again.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open IteratorCells.Id (numberProto)


def replacement := str "unlikelyValue"

def trial (h : Memory) : Input → V → Option V
  | .array _ answer,v => do
    guard (decide (v = num answer))
    return IteratorBuild.trial answer
  | .number n,.object i => do
    guard (decide (h.extra.wrapped = some (i,num n)))
    guard (checkedField h numberCtor protoKey (.object numberProto))
    guard (← Lineage.contains h i numberProto)
    return replacement
  | .number _,_ => none

def Chosen (h : Memory) : Input → V → V → Prop
  | .array _ answer,v,w => v = num answer ∧ w = IteratorBuild.trial answer
  | .number n,v,w =>
    ∃ i, v = .object i ∧ h.extra.wrapped = some (i,num n) ∧
      Reads h numberCtor protoKey (.object numberProto) ∧ Reach h i numberProto ∧
      w = replacement

theorem chosen {h a v w} (ok : trial h a v = some w) : Chosen h a v w := by
  cases a with
  | array =>
    obtain ⟨_,valid,finish⟩ := unpack ok
    cases finish
    exact ⟨of_decide_eq_true (guarded valid),rfl⟩
  | number n =>
    cases v with
    | object i =>
      obtain ⟨_,wrap,ok⟩ := unpack ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,chain,ok⟩ := unpack ok
      obtain ⟨_,instanceOf,ok⟩ := unpack ok
      cases ok
      exact ⟨i,rfl,of_decide_eq_true (guarded wrap),checked_get (guarded found),
        (Lineage.contains_iff chain).mp (guarded instanceOf),rfl⟩
    | _ => cases ok

def probe (a : Input) (old : Nat) (h : Memory) (i : Nat) : Option Memory := do
  let v ← Indexed.read h i (indexKey 0)
  let w ← trial h a v
  let o ← h.node i
  guard (decide (Arrays.lengthOf o = some (1,true)))
  let t ← CopyScripts.verify h i [48] v w
  guard (checkedField t i (indexKey 0) (num old))
  return t

def Retested (h : Memory) (i : Nat) (o : Object) (v w : V) :=
  let k := indexKey 0
  let changed := o.put k (.fresh w)
  let u := h.setNode i changed
  Arrays.Inside.perform IteratorCells.invoke h i o 1 true k w 1 = some (.normal true,u) ∧
  Arrays.Inside.perform IteratorCells.invoke u i changed 1 true k v 1 =
    some (.normal true,u.setNode i (changed.put k (.fresh v)))

def Probed (a : Input) (old : Nat) (h : Memory) (i : Nat) (t : Memory) :=
  ∃ (v w : V) (o final : Object), Reads h i (indexKey 0) v ∧ Chosen h a v w ∧
    CopyScripts.Probed IteratorCells.invoke h i (indexKey 0) v w t ∧
    h.node i = some o ∧ Arrays.lengthOf o = some (1,true) ∧ Retested h i o v w ∧
    t.node i = some final ∧ final.own (indexKey 0) = none ∧ Reads t i (indexKey 0) (num old)

theorem probed {a old h i t} (ok : probe a old h i = some t) : Probed a old h i t := by
  obtain ⟨v,seen,ok⟩ := unpack ok
  obtain ⟨w,prepared,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,length,ok⟩ := unpack ok
  obtain ⟨u,written,ok⟩ := unpack ok
  obtain ⟨_,inherited,ok⟩ := unpack ok
  cases ok
  obtain ⟨_,atObject,slot,_⟩ := CopyScripts.verified_iff.mp written
  cases Option.some.inj (atObject.symm.trans node)
  obtain ⟨_,_,_,final,_,after,gone,_⟩ := CopyScripts.verify_frame written
  exact ⟨v,w,_,final,Indexed.get_data seen _,chosen prepared,CopyScripts.verify_sound _ written,
    node,of_decide_eq_true (guarded length),Arrays.OwnOnly.writes node slot
      (show (Key.string [48]).arrayIndex = some 0 from rfl) (Nat.zero_lt_succ 0) _ w true,
    after,gone,checked_get (guarded inherited)⟩
end JsProof.Test262.ArrayConcatCreate
