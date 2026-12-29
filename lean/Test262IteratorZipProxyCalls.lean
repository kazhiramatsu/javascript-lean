import Test262IteratorZipProxyDispatch

/-!
Mirror only the three property reads used by the ordinary iterator
machinery. Their hidden accessors execute the real proxy dispatch.
Own keys, descriptor checks and keyed value reads use dispatch directly
and never enumerate the mirror.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod)
open Objects.Proxies (Link Report)

def arrayOps : Indexed.Ops State := Indexed.plain ⟨0,arrayProto⟩

def dense (h : Memory) (xs : List V) : Option (ObjectId × Memory) := do
  let obj ← Arrays.literal (some arrayProto) (xs.map some)
  return h.allocate obj

def cursor (h : Memory) (array : ObjectId) : ObjectId × Memory :=
  let (id,t) := h.allocate {prototype := some arrayIterProto}
  let c := (Indexed.start t array .value).cursor
  (id,{t with extra := {t.extra with cursors := (id,c)::t.extra.cursors}})

def arrayNext (h : Memory) (id : ObjectId) : Option Answer := do
  let c ← findId id h.extra.cursors
  let (pair,w) ← Indexed.next arrayOps ⟨h,c⟩
  let t := w.heap
  return (.normal (.object pair),{t with extra := {t.extra with cursors :=
    (id,w.cursor)::t.extra.cursors}})

theorem array_stepped {h i v t} (ok : arrayNext h i = some (.normal v,t)) :
    ∃ c pair w, findId i h.extra.cursors = some c ∧ Indexed.Step arrayOps ⟨h,c⟩ (pair,w) ∧
      v = .object pair ∧ t.extra.cursors = (i,w.cursor)::w.heap.extra.cursors := by
  obtain ⟨c,cur,ok⟩ := unpack ok
  obtain ⟨⟨p,w⟩,ran,eq⟩ := unpack ok
  cases eq
  exact ⟨_,_,_,cur,Indexed.step_iff.mp ran,rfl,rfl⟩

def log (h : Memory) : Option Text → Memory
  | none => h
  | some s => record h s

def stepCall (h : Memory) (f self : ObjectId) : Option Answer := do
  let c ← h.extra.custom
  guard (decide (c.self = self))
  if f = Fn.method.id then
    return (.normal (.object self),log h c.start)
  if f = Fn.advance.id then
    let t := record h c.advance
    guard (Indexed.read t c.cursor nextKey = some (.object cursorNext))
    return ← arrayNext t c.cursor
  guard (f = Fn.leave.id)
  let msg ← c.close
  let (i,t) := (record h msg).allocate root
  return (.normal (.object i),t)

theorem correct_self {h f self out} (ok : stepCall h f self = some out) :
    ∃ c, h.extra.custom = some c ∧ c.self = self := by
  obtain ⟨c,info,ok⟩ := unpack ok
  obtain ⟨_,guardedSelf,_⟩ := unpack ok
  exact ⟨c,info,of_decide_eq_true (guarded guardedSelf)⟩

def options (h : Memory) (f self : ObjectId) : Option Answer := do
  let (i,q) ← h.extra.trial
  guard (i = self)
  if f = Fn.mode.id then return (.normal q.mode,record h q.modeTag)
  guard (f = Fn.padding.id)
  let (pad,t) ← dense (record h q.paddingTag) []
  return (.normal (.object pad),t)

def ordinary (h : Memory) (f self : ObjectId) : Option Answer := do
  if f = valuesId then
    let (id,t) := cursor h self
    return (.normal (.object id),t)
  if f = cursorNext then return ← arrayNext h self
  if f = Fn.wrap.id then return (.normal (.object (← h.extra.inner)),h)
  if f = Fn.mode.id ∨ f = Fn.padding.id then return ← options h f self
  stepCall h f self

def toKey (f : ObjectId) : Option Key :=
  if f = Fn.bridgeSymbol.id then some (.symbol symbol)
  else if f = Fn.bridgeNext.id then some nextKey
  else if f = Fn.bridgeReturn.id then some returnKey
  else none

def call (f : ObjectId) (receiver : V) (args : List V) (h : Memory) : Answer :=
  match receiver,args with
  | .object i,[] =>
    match toKey f with
    | some k => via h i k
    | none => (ordinary h f i).getD (abort h)
  | _,_ => abort h

def hooks : Hooks State where
  call := call
  callable _ f := f == valuesId || f == cursorNext || (22 <= f && f < 35)

def access : Zip.Access State where
  ownKeys := Proxies.keys api
  own := Proxies.own api
  read h i k := Proxies.get api call h i k (.object i)

theorem mirrored {h i f k} (found : h.node i = some shadow)
    (field : shadow.own k = some (.accessor (some f) none true true))
    (matched : toKey f = some k) (fuel : Nat) :
    Get call h i k (.object i) (fuel+1) (via h i k) := by
  refine ⟨_,.own found field,?_⟩
  rw [← show call f (.object i) [] h = via h i k by rw [call,matched]]
  exact .getter

theorem mirror_trap {h i f k} (found : h.node i = some shadow)
    (field : shadow.own k = some (.accessor (some f) none true true))
    (matched : toKey f = some k) (fuel : Nat)
    (safe : (via h i k).2.extra.failed = false) :
    Proxies.get api noCalls h i k (.object i) = get call h i k (.object i) (fuel+1) := by
  obtain ⟨_,_,_,real⟩ := real_trap safe
  exact real.trans (get_iff.mp (mirrored found field matched fuel)).symm

end JsProof.Test262.IteratorZipProxy
