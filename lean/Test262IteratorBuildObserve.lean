import Test262IteratorBuildConstruct

/-!
Resolve instanceof through the constructor's prototype property and
an ordinary prototype walk. The probe for index zero includes an
enumeration observation, write and restoration, then deletion.
The pinned property helper moves a small positive integer towards
zero and uses a different trial for zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)

def instanceOf (h : Memory) (id ctor : ObjectId) : Option Unit := do
  let .object proto ← Indexed.read h ctor (key "prototype") | none
  guard (← Lineage.contains h id proto)

def read (h : Memory) (i : ObjectId) (k : Key) (v : V) : Option Unit := do
  guard (decide (Indexed.read h i k = some v))

def trial (n : Nat) : V := ArrayFrom.index (if n = 0 then 1 else n-1)

def observe (h : Memory) (i : ObjectId) : Program → Option Memory
  | .forward _ arity first => do
    let .object a ← Indexed.read h i (key "args") | none
    read h a lengthKey (.primitive arity)
    read h a (indexKey 0) (.primitive first)
    instanceOf h i Id.ctor
    return h
  | .custom _ _ count arity => do
    instanceOf h i Id.ctor
    read h i (key "constructor") (.object Id.ctor)
    guard (decide (Datum.number h.extra.count = count ∧ h.extra.thisVal = .object i))
    read h (← h.extra.args) lengthKey (.primitive arity)
    return h
  | .emptyObject => do
    read h i (key "constructor") (.object Id.objectCtor)
    return h
  | .fallback n => do
    instanceOf h i Id.arrayCtor
    read h i lengthKey (.primitive n)
    return h
  | .replace _ _ _ n => CopyScripts.verify h i [48] (ArrayFrom.index n) (trial n)

variable {h z : Memory} {i j : ObjectId} {v : V} {k : Key}

theorem checked_instance (ok : instanceOf h i j = some ()) :
    ∃ proto, (∀ call, Get call h j (key "prototype") (.object j)
      h.nodes.length (.normal (.object proto),h)) ∧ Objects.Reach h i proto := by
  obtain ⟨value,get,rest⟩ := unpack ok
  cases value with
  | object proto =>
    obtain ⟨hit,contains,passed⟩ := unpack rest
    exact ⟨proto,Indexed.get_data get,(Lineage.contains_iff contains).mp (guarded passed)⟩
  | _ => cases rest

theorem checked_read (ok : read h i k v = some ()) (call : Calls State) :
    Get call h i k (.object i) h.nodes.length (.normal v,h) :=
  Indexed.get_data (of_decide_eq_true (guarded ok)) call

theorem checked_index {gen seed x n}
    (ok : observe h i (.replace gen seed x n) = some z) (call : Calls State) :
    CopyScripts.Probed call h i (indexKey 0) (ArrayFrom.index n) (trial n) z ∧
    ∃ o, z.node i = some o ∧ o.own (indexKey 0) = none := by
  obtain ⟨_,_,_,o,_,after,gone,_⟩ := CopyScripts.verify_frame
    (show CopyScripts.verify h i [48] (ArrayFrom.index n) (trial n) = some z from ok)
  exact ⟨CopyScripts.verify_sound call (name:=[48]) ok,o,after,gone⟩
end JsProof.Test262.IteratorBuild
