import Test262ProxyEnumerateSetup

/-!
The two array-value traversals are independent. The implicit for-of
uses IteratorStep and requires exhaustion. The explicit scripted calls
look up next each time and read both value and done. The source is a
proxy so all length and indexed reads go through its get path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEnumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open ProxyQuery (getterId setterId regexp box extras sibling)
open Proxies.Forward
open ProxyUpdate (StoreM Memory)
open ProxyQuery (privateKey)
open Objects.Iteration

def ops : Indexed.Ops Memory where
  proto := ⟨objectProto,arrayProto⟩
  length w i := do
    let .primitive (.number n) ← getThrough w.heap i lengthKey | none
    return (ArraySearch.toLength (ArraySearch.truncate n),w)
  element w i n := do
    let value ← getThrough w.heap i (indexKey n)
    return (value,w)

abbrev World := Indexed.World Memory

def create (h : StoreM) : Option (ObjectId × World) := do
  let .object method ← getThrough h innerId iteratorKey | none
  guard (method = valuesId)
  let (j,t) := h.allocate {prototype := some iterProto}
  return (j,Indexed.start t innerId .value)

def start (h : StoreM) : Option (ObjectId × World) := do
  let (j,w) ← create h
  let .object next ← getThrough w.heap j (key "next") | none
  guard (next = nextId)
  return (j,w)

def manual (j : ObjectId) (w : World) : List (V × Bool) → Bool
  | [] => w.cursor.source.isNone
  | (x,done)::xs =>
    match getThrough w.heap j (key "next") with
    | some (.object method) =>
      decide (method = nextId) &&
        match Indexed.next ops w with
        | none => false
        | some (atId,t) =>
          decide (Indexed.read t.heap atId IteratorResult.valueKey = some x) &&
          decide (Indexed.read t.heap atId IteratorResult.doneKey = some (flag done)) &&
          manual j t xs
    | _ => false

inductive Advances (j : ObjectId) : World → List (V × Bool) → Prop where
  | done : w.cursor.source = none → Advances j w []
  | step : getThrough w.heap j (key "next") = some (.object nextId) →
      Indexed.Step ops w (i,t) →
      Indexed.read t.heap i IteratorResult.valueKey = some x →
      Indexed.read t.heap i IteratorResult.doneKey = some (flag done) →
      Advances j t xs → Advances j w ((x,done)::xs)

theorem observed {j w xs} (ok : manual j w xs = true) : Advances j w xs := by
  induction xs generalizing w with
  | nil =>
    rw [manual] at ok
    exact .done (Option.isNone_iff_eq_none.mp ok)
  | cons check xs ih =>
    obtain ⟨x,done⟩ := check
    rw [manual] at ok
    split at ok
    next method got =>
      rw [Bool.and_eq_true] at ok
      rw [of_decide_eq_true ok.1] at got
      have test := ok.2
      split at test
      · contradiction
      next i t run =>
        rw [Bool.and_eq_true,Bool.and_eq_true] at test
        exact .step got (Indexed.step_iff.mp run) (of_decide_eq_true test.1.1)
          (of_decide_eq_true test.1.2) (ih test.2)
    · contradiction

def values (p : Program) (h : StoreM) : Bool :=
  match start h with
  | none => false
  | some (_,w) =>
    match Indexed.collect ops (p.values.length+1) w with
    | none => false
    | some (vs,t) =>
      decide (vs = p.values) &&
        match create t.heap with
        | none => false
        | some (j,u) => manual j u p.steps

def ValuesObserved (p : Program) (h : StoreM) :=
  ∃ i w t j u, start h = some (i,w) ∧ Indexed.Collected ops w p.values t ∧
    create t.heap = some (j,u) ∧ Advances j u p.steps

theorem traversed {p h} (ok : values p h = true) : ValuesObserved p h := by
  rw [values] at ok
  split at ok
  · contradiction
  next i w first =>
    split at ok
    · contradiction
    next vs t steps =>
      rw [Bool.and_eq_true] at ok
      rw [of_decide_eq_true ok.1] at steps
      have checked := ok.2
      split at checked
      · contradiction
      next j u last =>
        exact ⟨i,w,t,j,u,first,(Indexed.collect_iff.mp steps).1,last,observed checked⟩

end JsProof.Test262.ProxyEnumerate
