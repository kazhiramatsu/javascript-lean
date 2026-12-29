import Test262IteratorProposalStreamStep
import Test262IteratorStreamCalls

/-! Default Iterator subclass construction. The next getter is on
the class prototype. Its optional return method throws on every call.
The generator body consists only of literal yields or a local loop. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalForward
open Objects
open Values (Datum)
open IteratorProposalSteps (initial accessFn closeFn)
open IteratorTrace (Memory Cell)
open IteratorProposalClosing (readAt)
open IteratorStream (loop Yields loop_sound)
open GeneratorMeta (key)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)

inductive Source where
  | list (ns : List Nat)
  | loop (first limit : Nat)
  deriving Repr, Lean.ToExpr

def Source.values : Source → Option (List Datum)
  | .list ns => some (ns.map fun n => .number (.ofNat n))
  | .loop a b => IteratorStream.loop true (.ofNat b) 36 (.ofNat a)

def Produced (xs : List Datum) : Source → Prop
  | .list ns => xs = ns.map fun n => .number (.ofNat n)
  | .loop a b => Yields true (.ofNat b) (.ofNat a) xs

theorem produced {s : Source} {xs} (ok : s.values = some xs) : Produced xs s := by
  cases s with
  | list => cases ok; rfl
  | loop => exact loop_sound ok

def install (poison : Bool) (o : Object) :=
  let t := o.put nextKey (.accessor (some accessFn) none false true)
  if poison then t.put returnKey (.data (.object closeFn) true false true) else t

theorem next_member (p : Bool) (o : Object) :
    (install p o).own nextKey = some (.accessor (some accessFn) none false true) := by
  cases p
  · exact Object.own_put _ _ _
  · rw [install]
    dsimp only
    rw [ite_eq_left rfl,Object.own_put_other _ (show nextKey ≠ returnKey by decide)]
    exact Object.own_put _ _ _

theorem return_member (o : Object) :
    (install true o).own returnKey = some (.data (.object closeFn) true false true) :=
  Object.own_put _ _ _

def make (poison : Bool) : Option (ObjectId × Memory) := do
  let (cls,t) ← IteratorShape.derive initial
  let proto ← IteratorShape.readPrototype t cls
  let o ← t.node proto
  let h := t.setNode proto (install poison o)
  let (.normal (.object i),u) ← IteratorShape.construct h (some cls) | none
  return (i,u)

def Made (poison : Bool) (i : ObjectId) (u : Memory) :=
  ∃ cls t proto o h, IteratorShape.Derived initial cls t ∧ readAt t (key "prototype") cls proto ∧
    t.node proto = some o ∧ h = t.setNode proto (install poison o) ∧
    IteratorShape.construct h (some cls) = some (.normal (.object i),u) ∧ h.node i = none

theorem made {poison i u} (ok : make poison = some (i,u)) : Made poison i u := by
  unfold make at ok
  obtain ⟨⟨cls,t⟩,derived,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨proto,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,found,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨status,v⟩,built,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal value =>
    cases value with
    | object j =>
      cases ok
      obtain ⟨_,_,_,_,_,fresh,_⟩ := IteratorShape.fresh built
      exact ⟨cls,t,proto,o,_,IteratorShape.derived_iff.mp derived,
        IteratorShape.readPrototype_ok read,found,rfl,built,fresh⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.IteratorProposalForward
