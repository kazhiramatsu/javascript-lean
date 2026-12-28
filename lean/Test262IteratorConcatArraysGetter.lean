import Test262IteratorConcatArraysLoop

/-!
A class getter and its returned function increment separate counters.
The function captures a reference to the dense source array and calls
its genuine values operation. The spread is reconstructed as a fresh
array before applying the source comparison.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatArrays
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)

open IteratorInner (remember privateKey)

def values (h : Memory) (i : ObjectId) : Option Response := do
  guard (decide (staticRead h i iteratorKey = some (.object valuesFn)))
  beginAt h i

theorem array_iterator {h i out} (ok : values h i = some out) :
    (∀ call, Get call h i iteratorKey (.object i) h.nodes.length (.normal (.object valuesFn),h)) ∧
      beginAt h i = some out := by
  obtain ⟨_,hit,rest⟩ := unpack ok
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded hit)),rest⟩

def counting (h : Memory) (a : ObjectId) : Option Response := do
  let t ← bump h (some "iteratorGets")
  let (fn,u) := t.allocate func
  let z ← remember u fn (.object a)
  return (.normal (.object fn),z)

theorem captured {h a out} (ok : counting h a = some out) :
    ∃ t fn, bump h (some "iteratorGets") = some t ∧ t.node fn = none ∧
      out.1 = .normal (.object fn) ∧ localValue out.2 (privateKey fn) = some (.object a) := by
  obtain ⟨t,hit,rest⟩ := unpack ok
  obtain ⟨z,saved,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,hit,t.allocate_fresh {},rfl,(IteratorInner.remembered saved).2⟩

def called (h : Memory) (fn : ObjectId) : Option Response := do
  let .object i ← localValue h (privateKey fn) | none
  values (← bump h (some "iteratorCalls")) i

theorem invoked {h fn out} (ok : called h fn = some out) :
    ∃ i t, localValue h (privateKey fn) = some (.object i) ∧
      bump h (some "iteratorCalls") = some t ∧ values t i = some out := by
  obtain ⟨v,read,rest⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨t,hit,ran⟩ := unpack rest
    exact ⟨_,_,read,hit,ran⟩
  | _ => cases rest

def counts (a getter owner : ObjectId) : Actions :=
  extend ⟨fun h fn => fn == getter || (localValue h (privateKey fn)).isSome,
    fun fn self args h => do
      guard (decide (self = .object owner) && args.isEmpty)
      if fn = getter then counting h a else called h fn⟩ actions

def setupCounts (spec : Checked) : Option (Actions × ObjectId × ObjectId × Memory) := do
  let start := setLocal initial "iteratorGets" true (.primitive (.number spec.initial.gets))
  let start := setLocal start "iteratorCalls" true (.primitive (.number spec.initial.calls))
  let (i,h) ← literal start spec.array
  let (getter,t) := h.allocate func
  let (cls,u) := t.allocate (IteratorPlan.ctorObject (t.nodes.length+1) (some IteratorShape.functionProto))
  let (_,v) := u.allocate {prototype := some root,properties :=
    [(key "constructor",hidden cls),(iteratorKey,.accessor (some getter) none false true)]}
  let (owner,z) ← IteratorTrace.instanceOf v cls
  return (counts i getter owner,owner,i,z)

def matchesPair (h : Memory) (pair : Pair) :=
  decide (localValue h "iteratorGets" = some (.primitive (.number pair.gets))) &&
    decide (localValue h "iteratorCalls" = some (.primitive (.number pair.calls)))

def compared (h : Memory) (result source : ObjectId) : Option Unit := do
  let xs ← IteratorStream.readArray h result
  guard (decide (IteratorStream.readArray h source = some xs))

def counted (p : Checked) : Option Memory := do
  let (a,i,source,h) ← setupCounts p
  guard (matchesPair h p.before)
  let (s,t) ← begin a h [.object i]
  guard (matchesPair t p.acquired)
  let (xs,u) ← spread (hooks a s) t s.id
  let (result,z) ← array u xs
  guard (matchesPair z p.exhausted)
  compared z result source
  return z

theorem counting_order {p z} (ok : counted p = some z) :
    ∃ a i source h s t xs u result,
      setupCounts p = some (a,i,source,h) ∧ matchesPair h p.before = true ∧
      begin a h [.object i] = some (s,t) ∧ matchesPair t p.acquired = true ∧
      Spread.Expands (ops (hooks a s) s.id) t ⟨.exhausted,u,xs⟩ ∧
      array u xs = some (result,z) ∧ matchesPair z p.exhausted = true ∧
      compared z result source = some () := by
  obtain ⟨⟨a,i,source,h⟩,made,rest⟩ := unpack ok
  obtain ⟨_,before,rest⟩ := unpack rest
  obtain ⟨⟨s,t⟩,start,rest⟩ := unpack rest
  obtain ⟨_,acquired,rest⟩ := unpack rest
  obtain ⟨⟨xs,u⟩,visit,rest⟩ := unpack rest
  obtain ⟨⟨r,t⟩,built,rest⟩ := unpack rest
  obtain ⟨_,after,rest⟩ := unpack rest
  obtain ⟨⟨⟩,matched,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,_,_,_,_,_,_,_,made,guarded before,start,guarded acquired,
    (expanded visit).1,built,guarded after,matched⟩
end JsProof.Test262.IteratorConcatArrays
