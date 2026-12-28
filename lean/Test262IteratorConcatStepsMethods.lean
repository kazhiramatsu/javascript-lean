import Test262IteratorConcatStepsRead

/-!
Each invocation of the factory allocates its own callbacks.
An opening allocates the current iterator and its return method.
The captured counters are either ordinary numeric fields or a
single mutable lexical binding shared by all the trials.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatSteps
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
open IteratorConcat (Session initial installed begin ask)
open IteratorConcat (Payload)
open IteratorInner (privateKey remember)
open IteratorFrom (each each_iff Executed)


def increment (h : Memory) (i : ObjectId) (k : Key) : Option Memory := do
  let .primitive (.number n) ← staticRead h i k | none
  IteratorLimit.storeNumber h i k (← Compound.ArithmeticNumber.sum n (.ofNat 1))

theorem written {h i k z} (ok : increment h i k = some z) :
    ∃ n m, (∀ call, Get call h i k (.object i) h.nodes.length (.normal (.primitive (.number n)),h)) ∧
      Compound.ArithmeticNumber.sum n (.ofNat 1) = some m ∧
      Objects.Set IteratorLimit.noCalls h i k (.primitive (.number m)) (.object i) h.nodes.length (.normal true,z) := by
  obtain ⟨v,read,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number n =>
      obtain ⟨m,add,put⟩ := unpack rest
      exact ⟨_,_,IteratorPlan.static_get read,add,(IteratorLimit.stored put).1⟩
    | _ => cases rest
  | _ => cases rest

structure Iterable where
  method : ObjectId
  id : ObjectId

structure Extra where
  calls : ObjectId
  later : Iterable
  output : ObjectResult

structure Context where
  next : ObjectId
  body : Payload
  first : Iterable
  track : Option Extra

def iterable (h : Memory) : Iterable × Memory :=
  let (i,t) := h.allocate {}
  let (fn,u) := t.allocate func
  (⟨fn,i⟩,u.setNode i {prototype := some root,properties := [(iteratorKey,.fresh (.object fn))]})

def number (n : Number) : Descriptor := .fresh (.primitive (.number n))

def setup (h : Memory) (body : Payload) (mode : Option (Counts × ObjectResult)) : Context × Memory :=
  let (next,t) := h.allocate func
  match mode with
  | none =>
    let (i,z) := iterable t
    (⟨next,body,i,none⟩,z)
  | some (c,r) =>
    let (calls,u) := t.allocate {prototype := some root,properties :=
      [(key "nextCalls",number c.next),(key "returnCalls",number c.leave),(key "openCalls",number c.openCalls)]}
    let (i,v) := iterable u
    let (j,z) := iterable v
    (⟨next,body,i,some ⟨calls,j,r⟩⟩,z)

def arguments (c : Context) : List V :=
  .object c.first.id :: match c.track with
    | some e => [.object e.later.id]
    | none => []

def captured (h : Memory) (i : ObjectId) : Option (ObjectId × Memory) := do
  let (fn,t) := h.allocate func
  return (fn,← remember t fn (.object i))

theorem captures {h i fn z} (ok : captured h i = some (fn,z)) :
    h.node fn = none ∧ localValue z (privateKey fn) = some (.object i) := by
  obtain ⟨_,saved,eq⟩ := unpack ok
  cases eq
  exact ⟨h.allocate_fresh func,(IteratorInner.remembered saved).2⟩

def activate (c : Context) (h : Memory) : Option Response := do
  let (i,t) := h.allocate {}
  let (fn,u) ← if c.track.isSome then captured t i else some (c.next,t)
  let (r,z) ← captured u i
  return (.normal (.object i),z.setNode i {prototype := some root,properties :=
    [(nextKey,.fresh (.object fn)),(returnKey,.fresh (.object r))]})

def activateLater (e : Extra) (h : Memory) : Option Response := do
  let t ← increment h e.calls (key "openCalls")
  let (fn,z) := IteratorTrace.insert t (.action ⟨none,.step e.output.done e.output.value⟩)
  return IteratorTrace.allocate z {prototype := some root,properties := [(nextKey,.fresh (.object fn))]}

def delegated (c : Context) (fn owner : ObjectId) (h : Memory) : Option Response := do
  guard (decide (localValue h (privateKey fn) = some (.object owner)))
  if staticRead h owner nextKey = some (.object fn) then
    let e ← c.track
    let t ← increment h e.calls (key "nextCalls")
    return ← IteratorConcat.interpret t c.body
  guard (decide (staticRead h owner returnKey = some (.object fn)))
  let t ← match c.track with
    | some e => increment h e.calls (key "returnCalls")
    | none => bump h (some "returnCalls")
  return IteratorTrace.allocate t {prototype := some root}

theorem before_step {c fn i h out}
    (selected : staticRead h i nextKey = some (.object fn))
    (ok : delegated c fn i h = some out) :
    ∃ e t, localValue h (privateKey fn) = some (.object i) ∧ c.track = some e ∧
      increment h e.calls (key "nextCalls") = some t ∧ IteratorConcat.interpret t c.body = some out := by
  obtain ⟨_,saved,rest⟩ := unpack ok
  dsimp only at rest
  simp only [selected,↓reduceIte] at rest
  obtain ⟨e,track,rest⟩ := unpack rest
  obtain ⟨t,changed,rest⟩ := unpack rest
  exact ⟨_,_,of_decide_eq_true (guarded saved),track,changed,rest⟩

def later (c : Context) (fn : ObjectId) : Bool :=
  match c.track with
  | none => false
  | some e => fn == e.later.method

def actions (c : Context) : Actions :=
  extend IteratorInner.methodEffects
    ⟨fun h fn => fn == c.first.method || later c fn || fn == c.next ||
      (localValue h (privateKey fn)).isSome,
     fun fn self args h => do
      guard args.isEmpty
      let .object i := self | none
      if fn == c.first.method then
        guard (i == c.first.id)
        return ← activate c h
      if later c fn then
        let e ← c.track
        guard (i == e.later.id)
        return ← activateLater e h
      if fn == c.next then
        guard (c.track.isNone && decide (staticRead h i nextKey = some (.object fn)))
        return ← IteratorConcat.interpret h c.body
      delegated c fn i h⟩
end JsProof.Test262.IteratorConcatSteps
