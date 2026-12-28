import Test262IteratorConcatArraysGetter

/-!
Separate the point where a method is acquired from the point where
it runs. Every log entry is written on invocation. An array collector
also handles a series of done results carrying a live value accessor.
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

def logged (h : Memory) (log : ObjectId) (spec : Logged) : Option Response := do
  guard (decide (staticRead h log (key "push") = some (.object pushId)))
  let t ← Iteration.Append.push h log [.primitive spec.label]
  let (i,u) ← literal t spec.values
  values u i

theorem written {h log spec out} (ok : logged h log spec = some out) :
    ∃ n t i u,
      Iteration.Append.Executes h (ArrayEnds.insert log n n [.primitive spec.label]).script t ∧
      literal t spec.values = some (i,u) ∧ values u i = some out := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨t,ran,rest⟩ := unpack rest
  obtain ⟨⟨i,u⟩,made,opened⟩ := unpack rest
  obtain ⟨_,_,_,_,_,plan⟩ := Iteration.Append.plan ran
  exact ⟨_,_,_,_,plan,made,opened⟩

def iterable (h : Memory) (log : ObjectId) (spec : Logged) : Actions × V × Memory :=
  let (fn,t) := h.allocate func
  let (i,u) := t.allocate {prototype := some root,properties := [(iteratorKey,.fresh (.object fn))]}
  let ops : Actions := ⟨fun _ f => f == fn,fun _ self args t => do
    guard (decide (self = .object i) && args.isEmpty)
    logged t log spec⟩
  (ops,.object i,u)

def readLog (h : Memory) (i : ObjectId) (ds : List Datum) :=
  decide (IteratorStream.readArray h i = some (ds.map Value.primitive))

def observation (a : Actions) (log : ObjectId) (s : Session) (h : Memory) (seen : After) :
    Option (Session × Memory) := do
  let (next,v,t) ← read a s h seen.done
  guard (decide (v = .primitive seen.value))
  guard (readLog t log seen.log)
  return (next,t)

theorem recorded {a log s h seen next t} (ok : observation a log s h seen = some (next,t)) :
    read a s h seen.done = some (next,.primitive seen.value,t) ∧
      IteratorStream.readArray t log = some (seen.log.map Value.primitive) := by
  obtain ⟨⟨q,v,z⟩,ran,rest⟩ := unpack ok
  obtain ⟨_,checked,rest⟩ := unpack rest
  obtain ⟨_,valid,eq⟩ := unpack rest
  cases eq
  have same : v = .primitive seen.value := of_decide_eq_true (guarded checked)
  cases same
  exact ⟨ran,of_decide_eq_true (guarded valid)⟩

def ordered (p : Order) : Option Memory := do
  let (log,h) := initial.allocate IteratorStream.fresh
  let (a,i,t) := iterable h log p.first
  let (b,j,u) := iterable t log p.last
  let c := extend a (extend b actions)
  let (s,v) ← begin c u [i,j]
  guard (readLog v log p.initial)
  let (q,w) ← observation c log s v p.before
  let (_,z) ← observation c log q w p.after
  return z

def emptyResult (h : Memory) : Option Response := do
  let (fn,t) := h.allocate func
  let (obj,u) := t.allocate {prototype := some root,properties :=
    [(valueKey,.accessor (some fn) none true true),(doneKey,.fresh (flag true))]}
  return (.normal (.object obj),← remember u fn (flag true))

def makeSource (h : Memory) : Option Response := do
  let (fn,t) := h.allocate func
  let (obj,u) := t.allocate {prototype := some root,properties := [(nextKey,.fresh (.object fn))]}
  return (.normal (.object obj),← remember u fn (flag false))

def callback (opener : ObjectId) (fn : ObjectId) (h : Memory) : Option Response := do
  if fn = opener then return ← makeSource h
  let .primitive (.flag getter) ← localValue h (privateKey fn) | none
  if getter then return (.normal .undef,← bump h (some "valueAccesses"))
  emptyResult h

theorem getter_increments {opener fn h out} (other : fn ≠ opener)
    (code : localValue h (privateKey fn) = some (flag true))
    (ok : callback opener fn h = some out) :
    out.1 = .normal .undef ∧ bump h (some "valueAccesses") = some out.2 := by
  rw [callback,ite_eq_right other] at ok
  change (do let .primitive (.flag getter) ← localValue h (privateKey fn) | none
             if getter then return (.normal .undef,← bump h (some "valueAccesses"))
             emptyResult h) = some out at ok
  rw [code] at ok
  change (do return (.normal .undef,← bump h (some "valueAccesses"))) = some out at ok
  obtain ⟨_,ran,eq⟩ := unpack ok
  cases eq
  exact ⟨rfl,ran⟩

def empty (n : Number) : Actions × V × Memory :=
  let h := setLocal initial "valueAccesses" true (.primitive (.number n))
  let (fn,t) := h.allocate func
  let (i,u) := t.allocate {prototype := some root,properties := [(iteratorKey,.fresh (.object fn))]}
  let a : Actions :=
    ⟨fun h id => id == fn || (localValue h (privateKey id)).isSome,
     fun id self args h => do
       let .object _ := self | none
       guard args.isEmpty
       callback fn id h⟩
  (a,.object i,u)

def done (n : Number) (copies : Nat) (v : Datum) : Option Memory := do
  let (a,i,h) := empty n
  let (s,t) ← begin a h (List.replicate copies i)
  let z ← arrayFrom a s t
  guard (decide (localValue z "valueAccesses" = some (.primitive v)))
  return z

theorem observed_accesses {n copies v z} (ok : done n copies v = some z) :
    ∃ a i h s t, empty n = (a,i,h) ∧ begin a h (List.replicate copies i) = some (s,t) ∧
      arrayFrom a s t = some z ∧ localValue z "valueAccesses" = some (.primitive v) := by
  obtain ⟨⟨s,t⟩,began,rest⟩ := unpack ok
  obtain ⟨u,ran,rest⟩ := unpack rest
  obtain ⟨_,valid,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,_,_,_,rfl,began,ran,of_decide_eq_true (guarded valid)⟩
end JsProof.Test262.IteratorConcatArrays
