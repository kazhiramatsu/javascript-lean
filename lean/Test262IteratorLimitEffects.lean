import Test262IteratorLimitConversion

/-!
A derived class installs its own next method. The next call mutates
the receiver, then creates a new getter with its own captured n.
A skip can create this descriptor without reading it. The getter
resolves the current valueGets array when it is actually invoked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLimit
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
open IteratorInner (remember privateKey)
open IteratorBox.Driver (core driver)

def storeNumber (h : Memory) (i : ObjectId) (k : Key) (n : Number) : Option Memory := do
  let (.normal true,t) ← set noCalls h i k (.primitive (.number n)) (.object i) h.nodes.length | none
  guard (!(data t).invalid)
  return t

theorem stored {h i k n t} (ok : storeNumber h i k n = some t) :
    Objects.Set noCalls h i k (.primitive (.number n)) (.object i) h.nodes.length (.normal true,t) ∧
    (data t).invalid = false := by
  obtain ⟨⟨exit,u⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal b =>
    cases b with
    | false => cases rest
    | true =>
      obtain ⟨_,valid,eq⟩ := unpack rest
      cases eq
      exact ⟨set_iff.mpr ran,IteratorTrace.false_of_guard valid⟩
  | _ => cases rest

def newLog (h : Memory) : Memory :=
  let (i,t) := h.allocate IteratorStream.fresh
  setLocal t "valueGets" true (.object i)

def getter (h : Memory) (fn receiver : ObjectId) : Option Response := do
  let o ← h.node receiver
  guard (decide (o.own valueKey = some (.accessor (some fn) none true true)))
  let .object log ← localValue h "valueGets" | none
  guard (decide (staticRead h log (key "push") = some (.object pushId)))
  let v ← localValue h (privateKey fn)
  let t ← Iteration.Append.push h log [v]
  return (.normal v,t)

theorem pushed {h fn i out} (ok : getter h fn i = some out) :
    ∃ log v n, localValue h "valueGets" = some (.object log) ∧
      localValue h (privateKey fn) = some v ∧ out.1 = .normal v ∧
      (∀ call, Get call h log (key "push") (.object log) h.nodes.length (.normal (.object pushId),h)) ∧
      Iteration.Append.Executes h (ArrayEnds.insert log n n [v]).script out.2 := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨r,got,rest⟩ := unpack rest
  cases r with
  | object log =>
    obtain ⟨_,yes,rest⟩ := unpack rest
    obtain ⟨v,read,rest⟩ := unpack rest
    obtain ⟨t,run,eq⟩ := unpack rest
    cases eq
    obtain ⟨_,_,_,_,_,plan⟩ := Iteration.Append.plan run
    exact ⟨_,_,_,got,read,rfl,IteratorPlan.static_get (of_decide_eq_true (guarded yes)),plan⟩
  | _ => cases rest

def deferred (h : Memory) (v : V) : Option Response := do
  let (fn,t) := h.allocate func
  let u ← remember t fn v
  return IteratorTrace.allocate u {prototype := some root,properties :=
    [(doneKey,.fresh (flag false)),(valueKey,.accessor (some fn) none true true)]}

theorem captured {h v out} (ok : deferred h v = some out) :
    ∃ fn u, h.node fn = none ∧ localValue u (privateKey fn) = some v ∧
      out = IteratorTrace.allocate u {prototype := some root,properties :=
        [(doneKey,.fresh (flag false)),(valueKey,.accessor (some fn) none true true)]} := by
  obtain ⟨u,saved,eq⟩ := unpack ok
  cases eq
  exact ⟨_,u,h.allocate_fresh func,(IteratorInner.remembered saved).2,rfl⟩

def next (h : Memory) (i : ObjectId) : Option Response := do
  let .primitive (.number n) ← staticRead h i (key "count") | none
  let m ← Compound.ArithmeticNumber.sum n (.ofNat 1)
  let t ← storeNumber h i (key "count") m
  let .primitive (.number len) ← staticRead t i Assign.lengthKey | none
  if len.lt m then
    return IteratorTrace.allocate t {prototype := some root,properties :=
      [(doneKey,.fresh (flag true)),(valueKey,.fresh .undef)]}
  deferred t (.primitive (.number m))

theorem increment {h i out} (ok : next h i = some out) :
    ∃ n m t len, staticRead h i (key "count") = some (.primitive (.number n)) ∧
      Compound.ArithmeticNumber.sum n (.ofNat 1) = some m ∧
      storeNumber h i (key "count") m = some t ∧
      staticRead t i Assign.lengthKey = some (.primitive (.number len)) ∧
      (len.lt m = false → deferred t (.primitive (.number m)) = some out) := by
  obtain ⟨v,hit,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number n =>
      obtain ⟨m,add,rest⟩ := unpack rest
      obtain ⟨t,put,rest⟩ := unpack rest
      obtain ⟨v,got,rest⟩ := unpack rest
      cases v with
      | primitive d =>
        cases d with
        | number len =>
          refine ⟨_,_,_,_,hit,add,put,got,?_⟩
          intro no
          dsimp only at rest
          rw [no] at rest
          exact rest
        | _ => cases rest
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def effects (method : ObjectId) : Actions :=
  ⟨fun h fn => fn == method || (localValue h (privateKey fn)).isSome,
   fun fn self args h => do
    let .object i := self | none
    guard args.isEmpty
    if fn == method then return ← next h i
    getter h fn i⟩

def declare (h : Memory) : Option (ObjectId × ObjectId × Memory) := do
  let (cls,t) ← IteratorShape.derive h
  let p ← IteratorShape.readPrototype t cls
  let proto ← t.node p
  let (fn,u) := t.allocate func
  return (cls,fn,u.setNode p (proto.put nextKey (hidden fn)))

def instantiate (h : Memory) (cls : ObjectId) (n len : Number) : Option (ObjectId × Memory) := do
  let (.normal (.object i),t) ← IteratorShape.construct h (some cls) | none
  let u ← storeNumber t i (key "count") n
  return (i,← storeNumber u i Assign.lengthKey len)

theorem constructed {h cls n len i z} (ok : instantiate h cls n len = some (i,z)) :
    ∃ t u, IteratorShape.construct h (some cls) = some (.normal (.object i),t) ∧
      h.node i = none ∧ storeNumber t i (key "count") n = some u ∧
      storeNumber u i Assign.lengthKey len = some z := by
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨u,first,rest⟩ := unpack rest
      obtain ⟨w,last,eq⟩ := unpack rest
      cases eq
      obtain ⟨_,_,_,_,_,fresh,_⟩ := IteratorShape.fresh ran
      exact ⟨_,_,ran,fresh,first,last⟩
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorLimit
