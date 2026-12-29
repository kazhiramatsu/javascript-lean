import Test262ArrayPrototypePair

/-! A descriptor containing only configurable on an absent index
creates an own data property with value undefined. It shadows the
data element with the same key on Array.prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrototypeIndex
open Objects Values
open Objects.Arrays
open ArrayPrototypePair (setup Built cleanup Clean)
open EnumerateOwnFlag (dispatch CallsQuery dispatched)
open Assign (indexKey)
open ArrayLengthRestore (Memory)

structure Program where
  index : Nat
  value : Nat
  expected : Nat
  typeName : Text
  deriving Repr, Lean.ToExpr

def own := Descriptor.data (.primitive .undef) false false false

def seen (h : Memory) (j i : Nat) (v : Objects.Value) : Bool :=
  decide (get ArraySize.inert h j (indexKey i) (.object j) 3 = some (.normal v,h))

def observe (p : Program) : Option Bool := do
  let h ← setup false p.value p.index
  let o ← dispatch h 1 .owns
  let _ ← cleanup h p.index
  return decide (o.prototype = some 6) &&
    decide (o.own (indexKey p.index) = some own) &&
    decide (lengthOf o = some (p.index+1,true)) &&
    seen h 6 p.index (Barrier.value p.expected) &&
    seen h 1 p.index (.primitive .undef) &&
    decide (p.typeName = Assignments.ascii "undefined")

def check (p : Program) := decide (observe p = some true)

def Verified (p : Program) : Prop :=
  ∃ h o t, Built false p.value p.index h ∧ CallsQuery h 1 .owns o ∧
    o.prototype = some 6 ∧ o.own (indexKey p.index) = some own ∧
    lengthOf o = some (p.index+1,true) ∧
    Get ArraySize.inert h 6 (indexKey p.index) (.object 6) 3 (.normal (Barrier.value p.expected),h) ∧
    Get ArraySize.inert h 1 (indexKey p.index) (.object 1) 3 (.normal (.primitive .undef),h) ∧
    p.typeName = Assignments.ascii "undefined" ∧ Clean h p.index t

theorem verified {p} (ok : check p = true) : Verified p := by
  have result : observe p = some true := of_decide_eq_true ok
  obtain ⟨h,built,step⟩ := Assign.bind_some_iff.mp result
  obtain ⟨o,method,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨t,last,done⟩ := Assign.bind_some_iff.mp step
  obtain ⟨steps,ty⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
  obtain ⟨steps,u⟩ := Bool.and_eq_true_iff.mp steps
  obtain ⟨steps,v⟩ := Bool.and_eq_true_iff.mp steps
  obtain ⟨steps,len⟩ := Bool.and_eq_true_iff.mp steps
  obtain ⟨proto,d⟩ := Bool.and_eq_true_iff.mp steps
  exact ⟨h,o,t,ArrayPrototypePair.setup_iff.mp built,dispatched method,of_decide_eq_true proto,
    of_decide_eq_true d,of_decide_eq_true len,get_iff.mpr (of_decide_eq_true v),
    get_iff.mpr (of_decide_eq_true u),of_decide_eq_true ty,ArrayPrototypePair.clean last⟩

end JsProof.Test262.ArrayPrototypeIndex
