import Test262YieldSpreadSyntax
import Test262PrivateGeneratorPrepare

/-!
Closure selection for a free generator, an object generator method, a public class method or a private class method returned by a getter. Private brand lookup and own property tests use disjoint stores. An inherited getter receives the instance itself.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

abbrev Store := Classes.Store

structure Hidden where
  owner : ClassHome
  instanceName : Option String
  label : String
  ctor : ObjectId
  proto : ObjectId
  receiver : ObjectId
  getter : ObjectId
  deriving Repr

def Hidden.address (s : Hidden) : Classes.Address := ⟨s.receiver,s.ctor,s.label⟩

def Hidden.table (s : Hidden) (fn : ObjectId) : Classes.PrivateGenerator.Table :=
  let capture : Classes.PrivateGenerator.Capture := ⟨s.ctor,s.label⟩
  {methods := [(fn,capture)], getters := [(s.getter,capture)]}

def Hidden.target (s : Hidden) (p : Probe) : Option ObjectId := do
  guard (p.key == units ("#" ++ s.label))
  if p.target == s.owner.name then return if p.prototype then s.proto else s.ctor
  guard (!p.prototype && s.instanceName == some p.target)
  return s.receiver

inductive Path where
  | direct
  | property (base : ObjectId) (name : String)
  | hidden (s : Hidden)
  deriving Repr

structure Binding where
  path : Path
  fn : ObjectId
  deriving Repr

def Home.install (h : Store) : Home → Option (Binding × Store)
  | .plain _ (.method key) => do
    let (o,t) := h.allocate {}
    let (fn,t) := t.allocate {}
    let t ← Classes.define t o key (.fresh (.object fn))
    return (⟨.property o key,fn⟩,t)
  | .plain _ _ =>
    let (fn,t) := h.allocate {}
    some (⟨.direct,fn⟩,t)
  | .extracted owner _ => do
    let (layout,t) ← Classes.links h none
    let target := if owner.isStatic then layout.ctor else layout.proto
    let (fn,t) := t.allocate {}
    let t ← Classes.define t target owner.method (.data (.object fn) true false true)
    return (⟨.property target owner.method,fn⟩,t)
  | .hidden owner label instanceName => do
    guard (owner.isStatic == instanceName.isNone)
    let (layout,t) ← Classes.links h none
    let target := if owner.isStatic then layout.ctor else layout.proto
    let (fn,t) := t.allocate {}
    let (getter,t) := t.allocate {}
    let t ← Classes.define t target owner.method (.accessor (some getter) none false true)
    let (receiver,t) := if owner.isStatic then (layout.ctor,t)
      else t.allocate {prototype := some layout.proto}
    let s : Hidden := ⟨owner,instanceName,label,layout.ctor,layout.proto,receiver,getter⟩
    let (.normal (),t) := Classes.install t s.address (.method fn) | none
    return (⟨.hidden s,fn⟩,t)

def Binding.probe (b : Binding) (h : Store) (p : Probe) : Option ObjectId := do
  let .hidden s := b.path | none
  let i ← s.target p
  let o ← h.node i
  guard (o.own (.string p.key)).isNone
  return i

def Hidden.read (s : Hidden) (fn : ObjectId) (h : Store) : Option Store := do
  guard (decide (Classes.findSlot h s.address = some (.method fn)))
  let key ← Classes.nameKey s.owner.method
  let (.normal (.object id),t) ← Objects.get
    (Classes.PrivateGenerator.dispatch (s.table fn)) h s.receiver key (.object s.receiver) 2 | none
  guard (id == fn)
  return t

def Binding.select (b : Binding) (h : Store) : Option Store := do
  match b.path with
  | .direct => return h
  | .property i key =>
    let fn ← Classes.publicMethod h i key
    guard (fn == b.fn)
    return h
  | .hidden s => s.read b.fn h

def PrivateRead (s : Hidden) (fn : ObjectId) (h t : Store) : Prop :=
  Classes.findSlot h s.address = some (.method fn) ∧
    ∃ key, Classes.nameKey s.owner.method = some key ∧
      Get (Classes.PrivateGenerator.dispatch (s.table fn)) h s.receiver key
        (.object s.receiver) 2 (.normal (.object fn),t)

theorem private_read {s : Hidden} {fn h t} (ok : s.read fn h = some t) :
    PrivateRead s fn h t := by
  rw [Hidden.read] at ok
  obtain ⟨_,hit,ok⟩ := unpack ok
  obtain ⟨key,keyOK,ok⟩ := unpack ok
  obtain ⟨⟨response,state⟩,read,ok⟩ := unpack ok
  have eq := allowed hit
  change decide (Classes.findSlot h s.address = some (.method fn)) = true at eq
  refine ⟨of_decide_eq_true eq,key,keyOK,?_⟩
  cases response with
  | typeError | throwValue => cases ok
  | normal v =>
    cases v with
    | primitive | symbol => cases ok
    | object id =>
      change (do guard (id == fn); return state) = some t at ok
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      have same' := Nat.eq_of_beq_eq_true (allowed same)
      cases same'
      exact get_iff.mpr read

theorem private_dispatch {s : Hidden} {fn h t} (ok : s.read fn h = some t) :
    Classes.PrivateGenerator.dispatch (s.table fn) s.getter (.object s.receiver) [] h =
      (.normal (.object fn),h) := by
  apply Classes.PrivateGenerator.branded (capture := ⟨s.ctor,s.label⟩)
  · rw [Hidden.table]
    change Classes.lookup s.getter [(s.getter,Classes.PrivateGenerator.Capture.mk s.ctor s.label)] = _
    rw [Classes.lookup,ite_eq_left rfl]
  · exact (private_read ok).1

theorem absent_private {b : Binding} {h p i} (checked : b.probe h p = some i) :
    ∃ s o, b.path = .hidden s ∧ s.target p = some i ∧
      h.node i = some o ∧ o.own (.string p.key) = none := by
  rw [Binding.probe] at checked
  cases path : b.path with
  | direct | property => rw [path] at checked; cases checked
  | hidden s =>
    rw [path] at checked
    obtain ⟨j,target,checked⟩ := unpack checked
    obtain ⟨o,node,checked⟩ := unpack checked
    obtain ⟨_,absence,checked⟩ := unpack checked
    cases checked
    exact ⟨s,o,rfl,target,node,Option.isNone_iff_eq_none.mp (allowed absence)⟩
end JsProof.Test262.YieldSpread
