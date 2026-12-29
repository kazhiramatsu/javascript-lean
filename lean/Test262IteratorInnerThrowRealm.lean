import Test262IteratorLazy

/-! Class declarations are evaluated in source order. A derived Error
constructor and the two iterator method tables have distinct identities.
The mapper constructs the inner iterator when invoked, after the helper
has begun processing the outer value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInnerThrow
open Objects Values
open GeneratorMeta (V key)
open IteratorTrace (Memory Cell Response stuck)
open IteratorClosure (Field)
open IteratorProxyValue (errorId)
open IteratorPlan (staticRead static_get)
open IteratorShape (ordinary functionProto makeClass)
open Keyed.Constructor (nextKey)

inductive Site where
  | advance | done | value
  deriving Repr, Lean.ToExpr

structure Program where
  initial : Nat
  field : Field
  site : Site
  before : Bool
  custom : Bool
  after : Bool
  deriving Repr, Lean.ToExpr

structure Layout where
  outer : ObjectId
  error : ObjectId
  inner : ObjectId
  innerNext : ObjectId

def errorHeritage : ClassDefinition.Heritage Cell :=
  ⟨functionProto,fun i => i == errorId,fun h i =>
    get (IteratorStream.call ordinary) h i (key "prototype") (.object i) h.nodes.length⟩

def subclass (h : Memory) : Option (ObjectId × Memory) := do
  let (.normal parent,t) ← ClassDefinition.select errorHeritage h (.object errorId) | none
  return makeClass t parent

def Subclass (h : Memory) (i : ObjectId) (t : Memory) :=
  ∃ parent u, ClassDefinition.Selected errorHeritage h (.object errorId) (.normal parent,u) ∧
    makeClass u parent = (i,t)

theorem subclassed {h i t} (ok : subclass h = some (i,t)) : Subclass h i t := by
  obtain ⟨⟨exit,u⟩,selected,rest⟩ := Assign.bind_some_iff.mp ok
  cases exit with
  | normal parent =>
    exact ⟨parent,u,ClassDefinition.select_iff.mp selected,Option.some.inj rest⟩
  | _ => cases rest

def innerClass (h : Memory) : Option (ObjectId × ObjectId × Memory) := do
  let (cls,t) ← IteratorShape.derive h
  let p ← IteratorShape.readPrototype t cls
  let owner ← t.node p
  let (z,_) := IteratorAdapt.install t p owner false
  let .object fn ← staticRead z p nextKey | none
  return (cls,fn,z)

def Inner (h : Memory) (cls fn : ObjectId) (z : Memory) :=
  ∃ t p owner, IteratorShape.Derived h cls t ∧ IteratorShape.readPrototype t cls = some p ∧
    t.node p = some owner ∧ (IteratorAdapt.install t p owner false).1 = z ∧
    (∀ op : Calls Cell, Get op z p nextKey (.object p) z.nodes.length (.normal (.object fn),z))

theorem inner_declared {h cls fn z} (ok : innerClass h = some (cls,fn,z)) : Inner h cls fn z := by
  obtain ⟨⟨j,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,proto,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,method,eq⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | object id =>
    cases eq
    exact ⟨t,p,o,IteratorShape.derived_iff.mp made,proto,node,rfl,static_get method⟩
  | _ => cases eq

def setup (f : Field) : Option (Layout × Memory) := do
  let (cls,t) ← IteratorLazy.declare IteratorClosure.realm (some f)
  let (err,u) ← subclass t
  let (inner,fn,z) ← innerClass u
  let (i,h) ← IteratorLazy.create z cls (some f)
  return (⟨i,err,inner,fn⟩,h)

def Prepared (f : Field) (l : Layout) (h : Memory) :=
  ∃ cls t u z, IteratorLazy.Declared IteratorClosure.realm (some f) cls t ∧
    Subclass t l.error u ∧ Inner u l.inner l.innerNext z ∧
    IteratorLazy.Created z cls (some f) l.outer h

theorem prepared {f l h} (ok : setup f = some (l,h)) : Prepared f l h := by
  unfold setup at ok
  obtain ⟨⟨cls,t⟩,declared,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨err,u⟩,error,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨inner,fn,z⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,v⟩,obj,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨cls,t,u,z,IteratorLazy.declared declared,subclassed error,inner_declared second,
    IteratorLazy.created obj⟩

def raise (h : Memory) (err : ObjectId) : Response :=
  match IteratorTrace.instanceOf h err with
  | some (i,t) => (.throwValue (.object i),t)
  | none => stuck h

theorem raised {h i t err} (ok : raise h err = (.throwValue (.object i),t)) (op : Calls Cell) :
    ∃ p, Get op h err (key "prototype") (.object err) h.nodes.length
      (.normal (.object p),h) ∧ h.node i = none ∧ t.node i = some {prototype := some p} := by
  unfold raise at ok
  split at ok
  next made =>
    cases ok
    obtain ⟨p,hit,fresh,node⟩ := IteratorTrace.instanceOf_fresh made
    exact ⟨p,static_get hit op,fresh,node⟩
  · cases ok

end JsProof.Test262.IteratorInnerThrow
