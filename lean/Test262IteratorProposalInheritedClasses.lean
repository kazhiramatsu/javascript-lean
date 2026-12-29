import Test262IteratorProposalClosing

/-! An Iterator subclass owns return and each direct descendant owns
a fresh next function. Constructors, prototypes and methods receive
different identities even for siblings with identical source bodies. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalInherited
open Objects
open IteratorTrace (Memory Cell)
open IteratorProposalSteps (Step closeFn initial)
open IteratorProposalClosing (closeMember)
open GeneratorMeta (key)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)

structure Declaration where
  name : String
  code : Step
  deriving Repr, Lean.ToExpr

structure Leaf where
  decl : Declaration
  ctor : ObjectId
  fn : ObjectId

abbrev Table := List (String × Leaf)

def base : Option (ObjectId × Memory) := do
  let (cls,t) ← IteratorShape.derive initial
  let p ← IteratorShape.readPrototype t cls
  let o ← t.node p
  return (cls,t.setNode p (o.put returnKey (closeMember .count)))

def Base (cls : ObjectId) (h : Memory) :=
  ∃ t p o, IteratorShape.Derived initial cls t ∧
    IteratorProposalClosing.readAt t (key "prototype") cls p ∧ t.node p = some o ∧
    h = t.setNode p (o.put returnKey (closeMember .count))

theorem based {cls h} (ok : base = some (cls,h)) : Base cls h := by
  unfold base at ok
  obtain ⟨⟨i,t⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,atP,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨t,p,o,IteratorShape.derived_iff.mp made,IteratorShape.readPrototype_ok read,atP,rfl⟩

def heritage (cls : ObjectId) : ClassDefinition.Heritage Cell :=
  {IteratorShape.heritage with constructor := fun i => decide (i = cls)}

def install (o : Object) (id : ObjectId) := o.put nextKey (.data (.object id) true false true)

theorem shape (o : Object) (id : ObjectId) :
    (install o id).own nextKey = some (.data (.object id) true false true) ∧
    (install o id).own returnKey = o.own returnKey := by
  exact ⟨Object.own_put _ _ _,Object.own_put_other o (show returnKey ≠ nextKey by decide) _⟩

def derive (cls : ObjectId) (h : Memory) (d : Declaration) : Option (Leaf × Memory) := do
  let (.normal parent,s) ← ClassDefinition.select (heritage cls) h (.object cls) | none
  let (ctor,t) := IteratorShape.makeClass s parent
  let p ← IteratorShape.readPrototype t ctor
  let o ← t.node p
  let (fn,u) := t.allocate IteratorShape.ordinaryFunction
  return (⟨d,ctor,fn⟩,u.setNode p (install o fn))

def Derived (cls : ObjectId) (h : Memory) (d : Declaration) (leaf : Leaf) (g : Memory) :=
  ∃ parent s t p o u,
    ClassDefinition.Selected (heritage cls) h (.object cls) (.normal parent,s) ∧
    IteratorShape.makeClass s parent = (leaf.ctor,t) ∧
    IteratorProposalClosing.readAt t (key "prototype") leaf.ctor p ∧ t.node p = some o ∧
    t.allocate IteratorShape.ordinaryFunction = (leaf.fn,u) ∧ t.node leaf.fn = none ∧
    leaf.decl = d ∧ g = u.setNode p (install o leaf.fn)

theorem derived {cls h d leaf g} (ok : derive cls h d = some (leaf,g)) :
    Derived cls h d leaf g := by
  unfold derive at ok
  obtain ⟨⟨status,s⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal parent =>
    obtain ⟨p,read,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,node,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨parent,s,_,p,o,_,ClassDefinition.select_iff.mp got,rfl,IteratorShape.readPrototype_ok read,
      node,rfl,Heap.allocate_fresh _ IteratorShape.ordinaryFunction,rfl,rfl⟩
  | _ => cases ok

def classes (cls : ObjectId) (h : Memory) : List Declaration → Option (Table × Memory)
  | [] => some ([],h)
  | d::ds => do
    let (leaf,t) ← derive cls h d
    let (rest,u) ← classes cls t ds
    return ((d.name,leaf)::rest,u)

inductive Classes (cls : ObjectId) : Memory → List Declaration → Table → Memory → Prop where
  | nil : Classes cls h [] [] h
  | cons : Derived cls h d leaf t → Classes cls t ds rest u →
      Classes cls h (d::ds) ((d.name,leaf)::rest) u

theorem declared {cls h ds table u} (ok : classes cls h ds = some (table,u)) :
    Classes cls h ds table u := by
  induction ds generalizing h table with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨⟨leaf,t⟩,one,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨rest,g⟩,body,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .cons (derived one) (ih body)

end JsProof.Test262.IteratorProposalInherited
