import Test262PrototypeInstanceBuild
import ObjectStringSearch

/-! Both methods test an own descriptor only. The loop variant
separately concatenates the entire sequence of emitted keys in order
and checks the leftmost occurrence without assuming the name is present. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeInstance
open Objects Values
open EnumerateOwnFlag (Query dispatch CallsQuery dispatched)
open Strings.Occurrence (first At)

structure Probe where
  name : Text
  expected : Bool
  deriving Repr, Lean.ToExpr

inductive Tail where
  | again (probe : Probe)
  | index (needle : Text) (n : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Source
  query : Query
  rootType : Text
  recvType : Text
  probe : Probe
  tail : Tail
  deriving Repr, Lean.ToExpr

def Probe.ok (o : Object) (q : Query) (p : Probe) :=
  decide (q.test o p.name = p.expected)

def observe (h : Heap Unit) (i : ObjectId) (o : Object) (q : Query) : Tail → Option Bool
  | .again p => some (p.ok o q)
  | .index needle n => do
    let (names,_) ← ForIn.run ForIn.still 12 h (ForIn.start i)
    return decide (first names.flatten needle 0 = some n)

def PassTail (h : Heap Unit) (i : ObjectId) (o : Object) (q : Query) : Tail → Prop
  | .again p => q.test o p.name = p.expected
  | .index needle n => ∃ names, ForIn.Walk ForIn.still h (ForIn.start i) names h ∧
      At names.flatten needle n ∧ ∀ j, j < n → ¬At names.flatten needle j

theorem observed {h i o q tail} (ok : observe h i o q tail = some true) :
    PassTail h i o q tail := by
  cases tail with
  | again p =>
    change q.test o p.name = p.expected
    exact of_decide_eq_true (Option.some.inj ok)
  | index needle n =>
    obtain ⟨⟨names,t⟩,ran,done⟩ := ForIn.unpack ok
    have walk := ForIn.sound ran
    cases walk.unchanged
    have hit : first names.flatten needle 0 = some n := of_decide_eq_true (Option.some.inj done)
    obtain ⟨_,atKey,minimal⟩ := (Strings.Occurrence.first_iff (Nat.zero_le _)).mp hit
    exact ⟨names,walk,atKey,fun j => minimal j (Nat.zero_le _)⟩

def execute (p : Program) : Option Bool := do
  let _ ← dispatch seed 0 p.query
  let (i,h) ← allocate p.source
  let _ ← dispatch h 0 p.query
  let o ← dispatch h i p.query
  let last ← observe h i o p.query p.tail
  return decide (functionType p.query.id = p.rootType) &&
    decide (functionType p.query.id = p.recvType) && p.probe.ok o p.query && last

def check (p : Program) := decide (execute p = some true)

def Verified (p : Program) : Prop :=
  ∃ i h root before o, Created i h p.source ∧
    CallsQuery seed 0 p.query before ∧ CallsQuery h 0 p.query root ∧ CallsQuery h i p.query o ∧
    Assignments.ascii "function" = p.rootType ∧ Assignments.ascii "function" = p.recvType ∧
    p.query.test o p.probe.name = p.probe.expected ∧ PassTail h i o p.query p.tail

theorem verified {p} (ok : check p = true) : Verified p := by
  have ran : execute p = some true := of_decide_eq_true ok
  unfold execute at ran
  obtain ⟨before,start,step⟩ := ForIn.unpack ran
  obtain ⟨⟨i,h⟩,new,step⟩ := ForIn.unpack step
  obtain ⟨root,standard,step⟩ := ForIn.unpack step
  obtain ⟨o,method,step⟩ := ForIn.unpack step
  obtain ⟨b,last,step⟩ := ForIn.unpack step
  have ⟨firstChecks,done⟩ := Bool.and_eq_true_iff.mp (Option.some.inj step)
  have ⟨types,probe⟩ := Bool.and_eq_true_iff.mp firstChecks
  have ⟨a,c⟩ := Bool.and_eq_true_iff.mp types
  rw [done] at last
  rw [intrinsic_type] at a c
  exact ⟨i,h,root,before,o,created new,dispatched start,dispatched standard,
    dispatched method,of_decide_eq_true a,of_decide_eq_true c,of_decide_eq_true probe,
    observed last⟩

end JsProof.Test262.PrototypeInstance
