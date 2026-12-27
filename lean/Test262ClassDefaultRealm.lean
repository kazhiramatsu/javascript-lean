import Test262ClassDefaultTrace

/-!
A small ordinary realm with distinct Object and Function prototypes,
class declaration slots, the built-in bind/apply methods, and Array's
iterator. Named and inferred class names are installed as own properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

open ObjectBox (Brand)
def applyId := ObjectBox.initial.nodes.length
def bindId := applyId + 1
def iteratorId := applyId + 2
def iteratorKey := Key.symbol 4

structure Machine where
  heap : World
  classes : List (String × Class) := []
  replaced : Option (ObjectId × Text) := none

def initial : Machine :=
  let h := (ObjectBox.initial.allocate (ObjectBox.functionObject 2)).2
  let h := (h.allocate (ObjectBox.functionObject 1)).2
  let h := (h.allocate (ObjectBox.functionObject 0)).2
  let fn := (ObjectBox.prototype .function).put (key "apply") (.data (.object applyId) true false true)
  let fn := fn.put (key "bind") (.data (.object bindId) true false true)
  let h := h.setNode Brand.function.prototype fn
  let h := h.setNode Brand.array.prototype
    ((ObjectBox.prototype .array).put iteratorKey (.data (.object iteratorId) true false true))
  {heap := put (put h "Object" (.object Brand.ordinary.ctor)) "Function" (.object Brand.function.ctor)}

def Machine.lookup (m : Machine) (name : String) : Option Class := do
  let (_,cls) ← m.classes.find? (fun pair => pair.1 == name)
  guard (decide (ObjectBox.lookup m.heap name = some (.object cls.id)))
  return cls

def Machine.fresh (m : Machine) (name : String) : Option Unit :=
  guard (ObjectBox.lookup m.heap name).isNone

def Machine.add (m : Machine) (name : String) (cls : Class) (h : World) : Machine :=
  {m with heap := put h name (.object cls.id), classes := (name,cls)::m.classes}

def newClass (h : World) (name : String) (arity : Nat) (parent : Option Layout) :
    Option (Layout × World) := do
  let (layout,t) := declare h parent
  let ctor ← t.node layout.ctor
  let ctor := ctor.put (key "name") (.data (str name) false false true)
  let ctor := ctor.put Assign.lengthKey (ObjectBox.lengthDescriptor arity)
  return (layout,t.setNode layout.ctor ctor)

def Machine.define (m : Machine) (name : String) (decl : Declaration) : Option Machine := do
  m.fresh name
  match decl with
  | .base body =>
    let (layout,h) ← newClass m.heap name body.arity none
    return m.add name (.base layout body) h
  | .derived base mode =>
    let superclass ← m.lookup base
    let parent ← superclass.layout
    guard (decide (ObjectBox.read m.heap superclass.id (key "prototype") =
      some (.object parent.prototype)))
    let (layout,h) ← newClass m.heap name mode.arity (some parent)
    return m.add name (.derived layout superclass mode) h

def Machine.bind (m : Machine) (name target : String) (args : List V) : Option Machine := do
  m.fresh name
  let cls ← m.lookup target
  guard (decide (ObjectBox.read m.heap cls.id (key "bind") = some (.object bindId)))
  let (_,t) := m.heap.allocate {prototype := some Brand.ordinary.prototype}
  let o ← t.node cls.id
  let (id,h) := t.allocate {(ObjectBox.functionObject 0) with prototype := o.prototype}
  return m.add name (.bound id cls args) h

def Machine.poison (m : Machine) (msg : Text) : Option Machine := do
  let (fn,h) := m.heap.allocate (ObjectBox.functionObject 0)
  let id := Brand.array.prototype
  let (.normal true,t) ← Objects.set plain.calls h id iteratorKey (.object fn) (.object id)
    h.nodes.length | none
  guard (decide (ObjectBox.read t id iteratorKey = some (.object fn)))
  return {m with heap := t,replaced := some (fn,msg)}

theorem poison_effect {m t : Machine} {msg : Text} (ok : m.poison msg = some t) :
    let (fn,h) := m.heap.allocate (ObjectBox.functionObject 0)
    let id := Brand.array.prototype
    Objects.Set plain.calls h id iteratorKey (.object fn) (.object id) h.nodes.length
      (.normal true,t.heap) ∧ t.replaced = some (fn,msg) ∧
      ObjectBox.read t.heap id iteratorKey = some (.object fn) := by
  unfold Machine.poison at ok
  obtain ⟨⟨tag,_⟩,write,ok⟩ := unpack ok
  cases tag with
  | normal b =>
    cases b <;> try cases ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    exact ⟨Objects.set_iff.mpr write,rfl,of_decide_eq_true (guarded seen)⟩
  | _ => cases ok

def Machine.descriptor (m : Machine) (owner : String) (proto : Bool) : Option (V × World) := do
  let cls ← m.lookup owner
  let layout ← cls.layout
  let id := if proto then layout.prototype else layout.ctor
  let field := if proto then "constructor" else "prototype"
  let obj ← m.heap.node id
  let some (.data v w e c) := obj.own (key field) | none
  return ObjectBox.literalObject m.heap [(key "value",v),(key "writable",flag w),
    (key "enumerable",flag e),(key "configurable",flag c)]

def Machine.array (m : Machine) (n : Nat) : Option (V × World) := do
  let obj ← Arrays.construct (some Brand.array.prototype) [num n]
  let (id,h) := m.heap.allocate obj
  return (.object id,{h with extra := {h.extra with arrays := id::h.extra.arrays}})

def Machine.initValue (m : Machine) : InitValue → Option (V × World)
  | .empty => some (.undef,m.heap)
  | .ordinary => some (ObjectBox.literalObject m.heap [])
  | .number n => some (num n,m.heap)
  | .array n => m.array n
  | .descriptor x p => m.descriptor x p
  | .bound .. => none

def Machine.init (m : Machine) (name : String) (value : InitValue) : Option Machine := do
  if let .bound target args := value then return ← m.bind name target args
  m.fresh name
  let (v,h) ← m.initValue value
  return {m with heap := put h name v}
end JsProof.Test262.ClassDefault
