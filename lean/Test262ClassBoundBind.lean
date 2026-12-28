import Test262ClassBoundRead

/-!
The prototype passed to the wrapper allocation is read from the
target class. The caller's object is retained as bound this. Ordinary
calls delegate to a class constructor, which rejects without effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ClassDefault (Machine argument Class Term)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

structure Binding where
  name : String
  id : ObjectId
  receiver : ObjectId
  fixedArgs : List V

structure State where
  env : Machine
  parent : Layout
  child : Layout
  functions : List Binding := []
  results : List String := []

def initial (p : Program) : Option State := do
  let m ← ClassDefault.initial.define p.parent (.base .pair)
  let m ← m.init p.object .ordinary
  let .base parent .pair ← m.lookup p.parent | none
  guard (decide (ObjectBox.read m.heap parent.ctor (key "prototype") =
    some (.object parent.prototype)))
  let (child,h) ← ClassDefault.newClass m.heap p.child 2 (some parent)
  let env := {m with heap := ObjectBox.put h p.child (.object child.ctor)}
  return ⟨env,parent,child,[],[]⟩

def lookup (s : State) (name : String) : Option Binding := do
  let fn ← s.functions.find? fun b => b.name == name
  guard (decide (ObjectBox.lookup s.env.heap name = some (.object fn.id)))
  return fn

def install (p : Program) (s : State) (name : String) (args : List V) (targetObj : Objects.Object)
    (receiver : ObjectId) : State :=
  let proto := targetObj.prototype
  let wrapper := {(ObjectBox.functionObject (2 - args.length)) with prototype := proto}
  let wrapper := wrapper.put (key "name") (.data (str ("bound " ++ p.child)) false false true)
  let (id,h) := s.env.heap.allocate wrapper
  let fn : Binding := ⟨name,id,receiver,args⟩
  {s with env := {s.env with heap := ObjectBox.put h name (.object id)},functions := fn::s.functions}

def bind (p : Program) (s : State) (x : String) (args : List V) : Option State := do
  s.env.fresh x
  guard (decide (ObjectBox.lookup s.env.heap p.child = some (.object s.child.ctor)))
  guard (decide (ObjectBox.read s.env.heap s.child.ctor (key "bind") = some (.object ClassDefault.bindId)))
  let r ← ClassDefault.objectId s.env.heap p.object
  let o ← s.env.heap.node s.child.ctor
  return install p s x args o r

def Bound (p : Program) (s t : State) (x : String) (args : List V) :=
  s.env.fresh x = some () ∧ ObjectBox.lookup s.env.heap p.child = some (.object s.child.ctor) ∧
  ObjectBox.read s.env.heap s.child.ctor (key "bind") = some (.object ClassDefault.bindId) ∧
  ∃ r o, ClassDefault.objectId s.env.heap p.object = some r ∧
    s.env.heap.node s.child.ctor = some o ∧ t = install p s x args o r

def fields (vs : List V) := [argument vs,argument vs.tail]

def target (s : State) (b : Binding) (vs : List V) : Class :=
  .derived s.child (.base s.parent .pair) (.literal (fields (b.fixedArgs ++ vs)))

def call (s : State) (x : String) (args : List V) : Option State := do
  let b ← lookup s x
  let _ ← ClassDefault.callArgs s.env (target s b args) (some (b.fixedArgs ++ args))
  let (.typeError,_) ← ClassDefault.withoutNew s.env (target s b args) | none
  return s

def Rejected (s t : State) (x : String) (args : List V) :=
  ∃ b, lookup s x = some b ∧
    ClassDefault.callArgs s.env (target s b args) (some (b.fixedArgs ++ args)) =
      some (b.fixedArgs ++ args) ∧
    ClassDefault.withoutNew s.env (target s b args) = some (.typeError,s.env.heap) ∧ t = s

variable {p : Program} {s t : State} {x : String} {args : List V}

theorem bound (ok : bind p s x args = some t) : Bound p s t x args := by
  obtain ⟨⟨⟩,fresh,more⟩ := unpack ok
  obtain ⟨_,target,more⟩ := unpack more
  obtain ⟨_,property,more⟩ := unpack more
  obtain ⟨_,receiver,more⟩ := unpack more
  obtain ⟨_,node,done⟩ := unpack more
  exact ⟨fresh,of_decide_eq_true (guarded target),of_decide_eq_true (guarded property),
    _,_,receiver,node,(Option.some.inj done).symm⟩

theorem call_rejected (ok : call s x args = some t) : Rejected s t x args := by
  obtain ⟨_,found,more⟩ := unpack ok
  cases more
  exact ⟨_,found,rfl,rfl,rfl⟩

theorem omitted : fields [] = [.undef,.undef] := rfl

theorem one (x : V) : fields [x] = [x,.undef] := rfl

theorem prepend (x y : V) (rest : List V) : fields ([x] ++ y::rest) = [x,y] := rfl
end JsProof.Test262.ClassBound
