import Test262AsyncClassSuperLayout
import Test262AsyncEdgeQueue

/-!
The visible result and dependent promise are different native objects. The two awaited scalars also need distinct hidden promises. Slot projects their chronological ledger allocations onto object identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSum
open JsProof.Values (Number Datum Text)
open AsyncEdge (Driver Op Execution)
open GeneratorMeta (V key flag str ascii)

open JsProof.Objects
open AsyncClassSuper (begin prepare reserved promise p)
open CallTarget (global read)
open FunctionNew (deny)

def arrow := (prepare "p").allocate (GeneratorMeta.fn 6 "" 0)
def returned := (arrow.2.allocate promise).2
def suspended := (returned.allocate promise).2
def saved := suspended.setNode global ((reserved "p").put p (TopLevel.varProperty (.object 11)))
def handler := FunctionNew.ordinary saved "" 1
def chained := (handler.2.allocate promise).2
def resumed := (chained.allocate promise).2

def prototype : Option Bool := do
  let (.normal (.object i),_) ← Objects.get deny saved global p (.object global) 2 | none
  let receiver ← saved.node i
  let (.normal (.object j),_) ← Objects.get deny saved global (key "Promise") (.object global) 2 | none
  let (.normal (.object proto),_) ← Objects.get deny saved j (key "prototype") (.object j) 1 | none
  pure (decide (receiver.prototype = some proto))

def Setup (strict : Bool) : Prop :=
  GlobalVar.Introduced global strict begin p (prepare "p") ∧
  arrow.1 = 10 ∧
  arrow.2.node 10 = some (GeneratorMeta.fn 6 "" 0) ∧
  returned.node 11 = some promise ∧ suspended.node 12 = some promise ∧
  GlobalVar.Placed global deny strict suspended p (.object 11) saved ∧
  read saved p (.object 11) ∧ read saved (key "Promise") (.object 8) ∧
  Get deny saved 8 (key "prototype") (.object 8) 1 (.normal (.object 7),saved) ∧
  prototype = some true ∧
  Get deny saved 11 (key "then") (.object 11) 2 (.normal (.object 9),saved) ∧
  handler.1 = 14 ∧
  handler.2.node 14 = some (FunctionNew.ordinaryFunction "" 1 13) ∧
  handler.2.node 13 = some (FunctionNew.ordinaryPrototype 14) ∧
  chained.node 15 = some promise

theorem setup (strict : Bool) : Setup strict :=
  ⟨GlobalVar.introduced rfl _,rfl,rfl,rfl,rfl,GlobalVar.placed _ rfl _,
    get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,rfl,rfl,rfl,rfl⟩

inductive Slot where
  | result | left | chainedResult | right

def Slot.number : Slot → Nat
  | .result => 0
  | .left => 1
  | .chainedResult => 2
  | .right => 3

def Slot.index : Slot → Objects.ObjectId
  | .result => 11
  | .left => 12
  | .chainedResult => 15
  | .right => 16

theorem retained (slot : Slot) : resumed.node slot.index = some promise := by cases slot <;> rfl

theorem injective {a b : Slot} : a.number = b.number ↔ a.index = b.index := by
  cases a <;> cases b <;> decide

end JsProof.Test262.AsyncSum
