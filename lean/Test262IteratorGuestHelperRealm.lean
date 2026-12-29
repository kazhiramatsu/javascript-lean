import Test262IteratorGuestLazy

/-! The user next and return have fresh identities outside both
intrinsic blocks. Their closed function bodies reuse the local
receiver and property rules of IteratorQuota. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuestHelper
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell data)
open IteratorForeign (home Read)
open IteratorQuota (Closed Closing)
open IteratorClosure (closedKey on)
open IteratorGuest (Row arrays)

structure Class where
  done : Bool
  value : Datum
  closing : Closing
  deriving Repr, Lean.ToExpr

def Class.plan (c : Class) : IteratorQuota.Plan :=
  ⟨.custom (.constant c.done c.value) (some c.closing),.map⟩

def error := home.nodes.length
def nextId := error + 2
def leaveId := error + 3

def origin : Memory :=
  let err := IteratorPlan.ctorObject (error+1) (some 13)
  let proto : Object := {prototype := some 14,properties :=
    [(key "constructor",IteratorPlan.hidden error)]}
  {home with nodes := home.nodes ++ [err,proto,
    IteratorShape.ordinaryFunction,IteratorShape.ordinaryFunction]}

def cls := origin.nodes.length

def methods (o : Object) :=
  (o.put Keyed.Constructor.nextKey (IteratorPlan.hidden nextId)).put
    Assignment.Closing.returnKey (IteratorPlan.hidden leaveId)

def declare : Option Memory := do
  let (id,t) ← IteratorShape.derive origin
  guard (decide (id = cls))
  let p ← IteratorShape.readPrototype t id
  let o ← t.node p
  return t.setNode p (methods o)

def Declared (h : Memory) :=
  ∃ t p o, IteratorShape.Derived origin cls t ∧ Read t cls (key "prototype") (.object p) ∧
    t.node p = some o ∧ h = t.setNode p (methods o)

theorem declared {h} (ok : declare = some h) : Declared h := by
  unfold declare at ok
  obtain ⟨⟨id,t⟩,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨p,d,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,e,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  have idEq := of_decide_eq_true (guarded b)
  subst id
  exact ⟨t,p,o,IteratorShape.derived_iff.mp a,IteratorShape.readPrototype_ok d,e,rfl⟩

def call (c : Class) (i : ObjectId) : Calls Cell := fun fn self args h =>
  if fn = leaveId then IteratorQuota.call c.plan i IteratorClosure.userReturn self args h
  else if fn = nextId then IteratorQuota.call c.plan i IteratorInputs.userNext self args h
  else arrays.call fn self args h

def base (c : Class) (i : ObjectId) : Assignment.Closing.Hooks Cell :=
  ⟨call c i,fun h fn => fn == nextId || fn == leaveId || arrays.callable h fn⟩

theorem closed_receiver {c i self args h}
    (valid : (data (call c i leaveId self args h).2).invalid = false) :
    self = .object i ∧ args = [] ∧ Closed h i c.closing (call c i leaveId self args h) := by
  rw [call,ite_eq_left rfl] at valid ⊢
  exact IteratorQuota.close_receiver (c := c.closing) (i := i) (self := self) (args := args)
    (h := h) (method := .map) (b := .constant c.done c.value) valid

end JsProof.Test262.IteratorGuestHelper
