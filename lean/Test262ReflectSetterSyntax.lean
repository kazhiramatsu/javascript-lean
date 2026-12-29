import Test262ReflectData
import Test262ArgumentsRules
import Test262EntrySequenceHooks

/-! One ordinary accessor, installed with Object.defineProperty. The
declaration lists delimit setup before and after its installation. Only
an existing script variable can capture 'this' or 'arguments'. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectSetter
open Objects
open Values (Text Datum)
open DescriptorScripts (V Store normalObject bindName)

inductive Initial where
  | scalar (d : Datum)
  | ordinary (parent : Option String)
  deriving Repr, Lean.ToExpr

abbrev Setup := List (String × Initial)

inductive Capture where
  | receiver | actuals | increment
  deriving Repr, Lean.ToExpr

structure Setter where
  params : List String
  actions : List (String × Capture)
  result : Datum
  deriving Repr, Lean.ToExpr

inductive Operand where
  | read (name : String)
  | argument (name : String) (index : Option Nat)
  | literal (d : Datum)
  deriving Repr, Lean.ToExpr

structure Code where
  initial : Setup
  owner : String
  field : Text
  setter : Setter
  later : Setup
  result : String
  target : String
  key : Text
  value : Datum
  receiver : Option String
  checks : List (Operand × Operand)
  deriving Repr, Lean.ToExpr

def objectId (h : Store) (x : String) : Option ObjectId := do
  let .object i ← DescriptorScripts.lookup h x | none
  guard (ReflectData.ordinary h i)
  return i

def declare (h : Store) (name : String) (v : V) : Option Store := do
  guard ((DescriptorScripts.lookup h name).isNone)
  return bindName h name v

def setup (h : Store) : Setup → Option Store
  | [] => some h
  | (x,.scalar d)::xs => do setup (← declare h x (.primitive d)) xs
  | (x,.ordinary parent)::xs => do
    let base ← match parent with
      | none => some DescriptorScripts.root
      | some p => objectId h p
    let (i,t) := h.allocate {prototype := some base}
    setup (← declare t x (.object i)) xs

def install (h : Store) (owner : ObjectId) (key : Text) : Option (ObjectId × Store) := do
  let obj ← h.node owner
  let (method,t) := h.allocate normalObject
  let changed ← Objects.Properties.define obj (.string key) {setter := some (some method)}
  return (method,t.setNode owner changed)

theorem installed {h t : Store} {owner method : ObjectId} {key : Text}
    (ok : install h owner key = some (method,t)) :
    ∃ obj u changed, h.node owner = some obj ∧ h.allocate normalObject = (method,u) ∧
      Objects.Properties.Applied obj (.string key) {setter := some (some method)} changed ∧
      t = u.setNode owner changed := by
  obtain ⟨obj,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨changed,written,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨obj,_,changed,node,rfl,Objects.Properties.define_iff.mp written,rfl⟩

end JsProof.Test262.ReflectSetter
