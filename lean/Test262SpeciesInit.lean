import Test262SpeciesSyntax

/-! Statements allocate objects and preserve identity by storing object
ids in the Script environment. A property reference selects the original
base before evaluation of the initializer. Assignment is limited to the
ordinary writable data path. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesScripts
open Objects

def descKey : Key := .string (Assignments.ascii "get")

def objectNamed (h : Realm) (id : String) : Option ObjectId := do
  let .object i ← lookup h id | none
  return i

def Reference.resolve (h : Realm) : Reference → Option ObjectId
  | .hostArray => some ArrayScripts.arrayCtor
  | .name localId => objectNamed h localId
  | .proxy localId => do entry (← objectNamed h localId) h.extra.records
  | .ctor localId => do
    let i ← objectNamed h localId
    let o ← h.node i
    let some (.data (.object c) ..) := o.own ArraySpecies.ctorKey | none
    return c

def vector (h : Realm) (xs : List V) : Option (ObjectId × Realm) := do
  let obj ← Arrays.literal (some ArrayScripts.arrayProto) (xs.map some)
  let (id,t) := h.allocate obj
  return (id,mark t id)

def literal (h : Realm) (xs : List Scalar) (nested : Bool) : Option (V × Realm) := do
  let items ← xs.mapM SearchScripts.Scalar.eval
  let (id,t) ← vector h (items.map Value.primitive)
  if nested then
    let (outer,u) ← vector t [.object id]
    return (.object outer,u)
  return (.object id,t)

def Initializer.eval (h : Realm) : Initializer → Option (V × Realm)
  | .scalar value => do return (.primitive (← value.eval),h)
  | .named name => do return (← lookup h name,h)
  | .array items nested => literal h items nested
  | .record len =>
    let o := match len with
      | none => plainObject
      | some n => plainObject.put Assign.lengthKey (.fresh (index n))
    let (id,t) := h.allocate o
    some (.object id,t)
  | .routine arity body =>
    let (id,t) := allocateFunction h arity body
    some (.object id,t)
  | .descriptor code =>
    let (fn,t) := allocateFunction h 0 code
    let (id,u) := t.allocate (plainObject.put descKey (.fresh (.object fn)))
    some (.object id,u)
  | .revocable => do
    let (target,t) ← vector h []
    return SpeciesScripts.revocable t target
  | .forward name => do
    let id ← objectNamed h name
    let (inner,t) := proxy h id
    let (outer,u) := proxy t inner
    return (.object outer,u)
  | .foreign useArray => do
    guard h.extra.foreign.isNone
    let t := foreignHeap h
    let (a,o) ← t.extra.foreign
    return (.object (if useArray then a else o),t)

def bind (fresh : Bool) (h : Realm) (name : String) (value : V) : Option Realm := do
  guard (fresh == (lookup h name).isNone)
  return put h name value

def own (h : Realm) (id : ObjectId) (k : Key) (value : V) : Option Realm := do
  match ← search h id k h.nodes.length with
  | none | some ⟨_,.data ..⟩ =>
    let (.normal true,t) ← Objects.set calls h id k value (.object id) h.nodes.length | none
    return t
  | _ => none

def write (h : Realm) (r : Reference) (k : Key) (init : Initializer) : Option Realm := do
  let id ← r.resolve h
  let (v,t) ← init.eval h
  let some base ← resolve t id | none
  guard (base == id && (k == ArraySpecies.ctorKey || k == ArraySpecies.speciesKey))
  own t id k v

def attributes (d : Option Descriptor) : Option (Bool × Bool) :=
  match d with
  | none => some (false,false)
  | some (.accessor _ none enumerable true) => some (enumerable,true)
  | some (.data _ _ enumerable true) => some (enumerable,true)
  | _ => none

def install (h : Realm) (id : ObjectId) (k : Key) (getter : ObjectId) : Option Realm := do
  let some target ← resolve h id | none
  let o ← h.node target
  guard (o.extensible && (k == ArraySpecies.ctorKey || k == ArraySpecies.speciesKey))
  let (en,conf) ← attributes (o.own k)
  return h.setNode target (o.put k (.accessor (some getter) none en conf))

def accessor (h : Realm) (r : Reference) (k : Key) (init : Initializer) : Option Realm := do
  let id ← r.resolve h
  let (.object desc,t) ← init.eval h | none
  let o ← t.node desc
  let [(key,.data (.object getter) ..)] := o.properties | none
  guard (key == descKey && callable t (.object getter))
  install t id k getter

theorem assignment {h t : Realm} {id : ObjectId} {k : Key} {v : V}
    (ok : own h id k v = some t) :
    Objects.Set calls h id k v (.object id) h.nodes.length (.normal true,t) := by
  obtain ⟨hit,_,rest⟩ := Assign.bind_some_iff.mp ok
  have setResult (done : (do
      let (.normal true,u) ← Objects.set calls h id k v (.object id) h.nodes.length | none
      return u) = some t) :
      Objects.Set calls h id k v (.object id) h.nodes.length (.normal true,t) := by
    obtain ⟨⟨tag,u⟩,found,eq⟩ := Assign.bind_some_iff.mp done
    cases tag with
    | normal b => cases b <;> cases eq; exact Objects.set_iff.mpr found
    | _ => cases eq
  cases hit with
  | none => exact setResult rest
  | some hit =>
    obtain ⟨_,d⟩ := hit
    cases d with
    | data => exact setResult rest
    | accessor => cases rest

theorem installed_getter {h t : Realm} {id fn : ObjectId} {k : Key}
    (ok : install h id k fn = some t) :
    ∃ target o en conf, resolve h id = some (some target) ∧ t.node target = some o ∧
      o.own k = some (.accessor (some fn) none en conf) := by
  obtain ⟨found,ready,rest⟩ := Assign.bind_some_iff.mp ok
  cases found with
  | none => cases rest
  | some target =>
    obtain ⟨_,atTarget,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨en,conf⟩,_,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨_,_,_,_,ready,Heap.node_setNode atTarget _,Object.own_put _ _ _⟩

end JsProof.Test262.SpeciesScripts
