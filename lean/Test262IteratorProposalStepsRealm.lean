import Test262IteratorProposalFirst

/-! Prepare an object literal inheriting from Iterator.prototype or
derive a subclass and invoke its default constructor. The next and
return members are installed at their source locations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalSteps
open Objects
open IteratorTrace (Memory Cell root)
open IteratorPlan (static_get staticRead hidden iterProto)
open IteratorShape (ordinaryFunction)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)

inductive Error where
  | typeError | harness
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Step where
  | onRead (err : Error)
  | onCall (err : Error)
  | nullResult
  | doneGetter (err : Error) (value : Nat)
  | valueGetter (done : Bool) (err : Error)
  deriving Repr, Lean.ToExpr

structure Form where
  derived : Bool
  body : Step
  close : Option Error
  deriving Repr, Lean.ToExpr

def harnessProto := IteratorProposal.initial.nodes.length
def advanceFn := harnessProto + 1
def accessFn := harnessProto + 2
def closeFn := harnessProto + 3

def initial : Memory :=
  let h := IteratorProposal.initial
  {h with nodes := h.nodes ++ [{prototype := some root},ordinaryFunction,ordinaryFunction,ordinaryFunction]}

def member (s : Step) (enumerable : Bool) : Descriptor :=
  match s with
  | .onRead _ => .accessor (some advanceFn) none enumerable true
  | _ => .data (.object advanceFn) true enumerable true

def install (a : Form) (o : Object) :=
  let withNext := o.put nextKey (member a.body (!a.derived))
  match a.close with
  | none => withNext
  | some _ => withNext.put returnKey (.accessor (some closeFn) none (!a.derived) true)

def instanceOfForm (a : Form) : Option (ObjectId × Memory) := do
  if a.derived then
    let (cls,t) ← IteratorShape.derive initial
    let proto ← IteratorShape.readPrototype t cls
    let o ← t.node proto
    let (.normal (.object i),h) ← IteratorShape.construct (t.setNode proto (install a o)) (some cls)
      | none
    return (i,h)
  return initial.allocate (install a {prototype := some iterProto})

inductive Instance (a : Form) : ObjectId → Memory → Prop where
  | literal (own : a.derived = false)
      (made : initial.allocate (install a {prototype := some iterProto}) = (i,h)) :
      Instance a i h
  | subclass (extending : a.derived = true) (classMade : IteratorShape.Derived initial cls t)
      (read : ∀ op : Calls Cell, Get op t cls (key "prototype") (.object cls)
        t.nodes.length (.normal (.object proto),t))
      (before : t.node proto = some o)
      (built : IteratorShape.construct (t.setNode proto (install a o)) (some cls) =
        some (.normal (.object i),h))
      (fresh : (t.setNode proto (install a o)).node i = none) :
      Instance a i h

theorem instance_created {a i h} (ok : instanceOfForm a = some (i,h)) : Instance a i h := by
  unfold instanceOfForm at ok
  cases derived : a.derived with
  | false =>
    rw [derived] at ok
    exact .literal derived (Option.some.inj ok)
  | true =>
    rw [derived,ite_eq_left rfl] at ok
    obtain ⟨⟨cls,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨proto,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨result,u⟩,built,done⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal obj =>
      cases obj with
      | object =>
        cases done
        obtain ⟨_,_,_,_,_,fresh,_⟩ := IteratorShape.fresh built
        exact .subclass derived (IteratorShape.derived_iff.mp made)
          (IteratorShape.readPrototype_ok read) node built fresh
      | _ => cases done
    | _ => cases done

theorem methods (a : Form) (o : Object) :
    (install a o).own nextKey = some (member a.body (!a.derived)) := by
  rw [install]
  cases a.close with
  | none => exact Object.own_put _ _ _
  | some =>
    dsimp only
    rw [Object.own_put_other _ (show nextKey ≠ returnKey by decide)]
    exact Object.own_put _ _ _

end JsProof.Test262.IteratorProposalSteps
