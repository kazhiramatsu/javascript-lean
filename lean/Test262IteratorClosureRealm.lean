import Test262IteratorInputs

/-! An iterator subclass can expose a 'closed' own field and a
return method. Class methods are installed on the derived prototype.
The public field is created on the fresh instance. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorClosure
open Objects
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead static_get hidden)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open IteratorTrace (Cell Memory Response)
open IteratorInputs (userNext callback)

def closedKey := key "closed"
def on (b : Bool) : V := .primitive (.flag b)

def userReturn := IteratorInputs.start.nodes.length
def realm : Memory := (IteratorInputs.start.allocate IteratorShape.ordinaryFunction).2

structure Field where
  initial : Bool
  write : Bool
  deriving Repr, Lean.ToExpr

def methods (o : Object) (field : Option Field) :=
  let p := o.put nextKey (hidden userNext)
  if field.isSome then p.put returnKey (hidden userReturn) else p

def initializeField (h : Memory) (i : ObjectId) (field : Option Field) : Option Memory := do
  match field with
  | none => return h
  | some f =>
    let obj ← h.node i
    guard (obj.extensible && (obj.own closedKey).isNone)
    return h.setNode i (obj.put closedKey (.fresh (on f.initial)))

def prepare (h : Memory) (field : Option Field) : Option (ObjectId × Memory) := do
  let (cls,t) ← IteratorShape.derive h
  let parent ← IteratorShape.readPrototype t cls
  let p ← t.node parent
  let ready := t.setNode parent (methods p field)
  let (.normal (.object i),u) ← IteratorShape.construct ready (some cls) | none
  return (i,← initializeField u i field)

def Prepared (h : Memory) (field : Option Field) (i : ObjectId) (s : Memory) :=
  ∃ cls t parent p u, IteratorShape.Derived h cls t ∧
    (∀ (calls : Calls Cell), Get calls t cls (key "prototype") (.object cls) t.nodes.length
        (.normal (.object parent),t)) ∧ t.node parent = some p ∧
    IteratorShape.construct (t.setNode parent (methods p field)) (some cls) =
      some (.normal (.object i),u) ∧ initializeField u i field = some s

theorem prepared {h field i s} (ok : prepare h field = some (i,s)) :
    Prepared h field i s := by
  obtain ⟨⟨cls,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨parent,proto,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨p,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨q,u⟩,constructed,rest⟩ := Assign.bind_some_iff.mp rest
  cases q with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨z,put,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨cls,t,parent,p,u,IteratorShape.derived_iff.mp made,
        IteratorShape.readPrototype_ok proto,node,constructed,put⟩
    | _ => cases rest
  | _ => cases rest

def readClosed (h : Memory) (i : ObjectId) : Option Bool := do
  let .primitive (.flag b) ← staticRead h i closedKey | none
  return b

theorem field_read {h i b} (ok : readClosed h i = some b) (calls : Calls Cell) :
    Get calls h i closedKey (.object i) h.nodes.length (.normal (on b),h) := by
  obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive d =>
    cases d with
    | flag => cases rest; exact static_get hit calls
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.IteratorClosure
