import Test262WeakTargetRead

/-!
A mutable ordinary constructor prototype differs from the initially
absent prototype of a bound wrapper. Adding the latter requires an
ordinary DefineOwnProperty transition. The bound function's internal
target is retained, but it is never invoked as the Reflect newTarget.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World functionObject)
open WeakLife (Brand Operand proto eval)
open Weak (Action Frame)
open KeyedTable (verifyRead)

open ObjectBox (put)
open CompoundAccess (plain)

structure Binding where
  wrapper : ObjectId
  target : ObjectId
  getter : ObjectId
  body : Getter

structure State where
  user : KeyedTable.State
  destination : String
  ordinary : List ObjectId := []
  hook : Option Binding := none

def bindId := WeakLife.initial.heap.nodes.length
def protoKey := key "prototype"
def errorCtor := bindId + 1
def errorProto := bindId + 2

def errorFunction := (functionObject 1).put protoKey (.data (.object errorProto) true false false)
def errorPrototype := KeyedTable.object.put (key "constructor") (.data (.object errorCtor) true false true)
def errorInstance := (Boxing.blank errorProto).put (key "message") (.fresh (str ""))

def initialHeap : World :=
  let id := ObjectBox.Brand.function.prototype
  let (i,h) := WeakLife.initial.heap.allocate (functionObject 1)
  let h := ((h.allocate errorFunction).2.allocate errorPrototype).2
  let o := (h.node id).getD {}
  h.setNode id (o.put (key "bind") (.data (.object i) true false true))

def remember (h : World) (i : ObjectId) : World :=
  {h with extra := {h.extra with functions := (i,.undef)::h.extra.functions}}

def ordinary (h : World) : ObjectId × World :=
  let (p,u) := h.allocate KeyedTable.object
  let o := (functionObject 0).put protoKey (.data (.object p) true false false)
  let (f,t) := u.allocate o
  (f,remember t f)

def declare (s : State) (x : String) : Option State := do
  guard (ObjectBox.lookup s.user.heap x).isNone
  let (f,t) := ordinary s.user.heap
  return {s with user := {s.user with heap := put t x (.object f)},ordinary := f :: s.ordinary}

def setup (p : Program) : Option State := do
  let h := put initialHeap p.variableName (if p.zero then num 0 else .undef)
  let s : State := ⟨{heap := h},p.variableName,[],none⟩
  p.functions.foldlM declare s

def setProto (s : State) (x : String) (e : Operand) : Option State := do
  let i ← KeyedTable.bound s.user x
  guard (s.ordinary.contains i)
  let (v,t) ← eval s.user e
  let (.normal true,h) ← Objects.set plain.calls t.heap i protoKey v (.object i) 1 | none
  return {s with user := {t with heap := h}}

def Updated (s : State) (x : String) (e : Operand) (z : State) :=
  ∃ i v t h, ObjectBox.lookup s.user.heap x = some (.object i) ∧ s.ordinary.contains i = true ∧
    WeakLife.Evaluated s.user v t e ∧
    Objects.Set plain.calls t.heap i protoKey v (.object i) 1 (.normal true,h) ∧
    z = {s with user := {t with heap := h}}

def descriptor (getter : ObjectId) : Objects.Properties.Fields := {getter := some (some getter)}

def attach (h : World) (wrapper getter : ObjectId) : Option World := do
  let o ← h.node wrapper
  guard (o.own protoKey).isNone
  let u ← Objects.Properties.define o protoKey (descriptor getter)
  return h.setNode wrapper u

def Attached (h : World) (wrapper getter : ObjectId) (t : World) :=
  ∃ o u, h.node wrapper = some o ∧ o.own protoKey = none ∧
    Objects.Properties.Applied o protoKey (descriptor getter) u ∧ t = h.setNode wrapper u

def define (s : State) (x : String) (hook : Getter) : Option State := do
  guard ((ObjectBox.lookup s.user.heap x).isNone && s.hook.isNone)
  let (id,h) := ordinary s.user.heap
  verifyRead h id (key "bind") (.object bindId)
  let (wrapper,t) := h.allocate (functionObject 0)
  let (getter,u) := ordinary (remember t wrapper)
  let v ← attach u wrapper getter
  return {s with user := {s.user with heap := put v x (.object wrapper)},hook := some ⟨wrapper,id,getter,hook⟩}

def Defined (s : State) (x : String) (hook : Getter) (z : State) :=
  ∃ id h w t getter u v, ObjectBox.lookup s.user.heap x = none ∧ s.hook = none ∧
    ordinary s.user.heap = (id,h) ∧ ClassBoxed.Data h id (key "bind") (.object bindId) ∧
    h.allocate (functionObject 0) = (w,t) ∧ h.node w = none ∧
    ordinary (remember t w) = (getter,u) ∧ Attached u w getter v ∧
    z = {s with user := {s.user with heap := put v x (.object w)},hook := some ⟨w,id,getter,hook⟩}

variable {s z : State} {x : String} {op : Operand} {h t : World}
  {owner getter : ObjectId} {hook : Getter}

theorem updated (ok : setProto s x op = some z) : Updated s x op z := by
  obtain ⟨_,known,more⟩ := unpack ok
  obtain ⟨_,present,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,computed,more⟩ := unpack more
  obtain ⟨⟨out,_⟩,assigned,done⟩ := unpack more
  cases out with
  | normal b =>
    cases b <;> cases done
    exact ⟨_,_,_,_,WeakLife.known known,guarded present,WeakLife.evaluated computed,
      set_iff.mpr assigned,rfl⟩
  | _ => cases done

theorem attached (ok : attach h owner getter = some t) : Attached h owner getter t := by
  obtain ⟨_,node,more⟩ := unpack ok
  obtain ⟨_,absent,more⟩ := unpack more
  obtain ⟨_,changed,done⟩ := unpack more
  cases done
  exact ⟨_,_,node,Option.isNone_iff_eq_none.mp (guarded absent),
    Objects.Properties.define_iff.mp changed,rfl⟩

theorem defined (ok : define s x hook = some z) : Defined s x hook z := by
  obtain ⟨_,fresh,more⟩ := unpack ok
  obtain ⟨⟨⟩,read,more⟩ := unpack more
  obtain ⟨_,changed,done⟩ := unpack more
  cases done
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (guarded fresh)
  exact ⟨_,_,_,_,_,_,_,Option.isNone_iff_eq_none.mp a,Option.isNone_iff_eq_none.mp b,
    rfl,KeyedTable.verify_iff.mp read,rfl,Heap.allocate_fresh _ (functionObject 0),rfl,
    attached changed,rfl⟩
end JsProof.Test262.WeakTarget
