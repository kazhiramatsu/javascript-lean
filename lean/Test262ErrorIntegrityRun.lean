import Test262ErrorFamilyAllocation
import ObjectIntegrityOrdinary

/-! A fresh Error or NativeError has ordinary integrity methods.
No name, value or descriptor shape is assumed for extra own properties.
In particular the test does not evaluate any stack accessor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ErrorIntegrity
open Objects
open ErrorFamily (World Family Message errorObject)
open Integrity (Level ordinary)

structure Program where
  family : Family
  message : Message
  level : Level
  expected : Bool
  deriving Repr, Lean.ToExpr

def initial : World := { helpers := .plain }

def SetAndChecked {S} (h : Heap S) (i : ObjectId) (level : Level) (expect : Bool) :=
  ∃ t, Integrity.apply ordinary h (.object i) (.set level) = some (.normal (.object i),t) ∧
    Integrity.apply ordinary t (.object i) (.check level) =
      some (.normal (.primitive (.flag expect)),t)

theorem any_slots {S} {h : Heap S} {i : ObjectId} {o : Objects.Object}
    (present : h.node i = some o) (keys : o.Unique) (level : Level) :
    SetAndChecked h i level true := by
  obtain ⟨t,change,test⟩ := Integrity.set_then_check present keys level
  refine ⟨t,?_,?_⟩
  · rw [Integrity.apply,Integrity.run_iff.mpr change]; rfl
  · rw [Integrity.apply,Integrity.run_iff.mpr test]; rfl

theorem constructed (f : Family) (m : Message) :
    initial.invoke f.name true m = some (initial.build f.proto m) := by
  cases f <;> rfl

theorem unique_keys (p : ObjectId) (m : Message) : (errorObject p m).Unique := by
  cases m with
  | absent | undef => exact List.nodup_nil
  | given text =>
    rw [ErrorFamily.message_defines]
    exact Objects.Object.Unique.put (show (errorObject p .absent).Unique from List.nodup_nil) _ _

def observe (p : Program) : Option Bool := do
  let (.object i,s) ← initial.invoke p.family.name true p.message | none
  let (.normal (.object _),t) ← Integrity.apply ordinary s.heap (.object i) (.set p.level) | none
  let (.normal (.primitive (.flag b)),_) ← Integrity.apply ordinary t (.object i) (.check p.level) | none
  return b

def check (p : Program) := decide (observe p = some p.expected)

def Verified (p : Program) : Prop :=
  (∃ i s, initial.invoke p.family.name true p.message = some (.object i,s) ∧
    initial.heap.node i = none ∧ s.heap.node i = some (errorObject p.family.proto p.message) ∧
    s.role i = .instanceData ∧ SetAndChecked s.heap i p.level p.expected) ∧
  (∀ {S : Type} {h : Heap S} {i o}, h.node i = some o → o.Unique →
    SetAndChecked h i p.level p.expected)

theorem verified {p} (ok : check p = true) : Verified p := by
  have hit := constructed p.family p.message
  have built := ErrorFamily.built initial p.family.proto p.message
  cases eq : initial.build p.family.proto p.message with
  | mk v s =>
    rw [eq] at hit built
    obtain ⟨i,rfl,fresh,found,brand,_⟩ := built
    obtain ⟨t,change,test⟩ := any_slots found (unique_keys _ _) p.level
    have accepted : observe p = some true := by
      unfold observe
      rw [hit]
      dsimp only [Bind.bind,Option.bind]
      rw [change]
      dsimp only [Bind.bind,Option.bind]
      rw [test];rfl
    have yes := Option.some.inj ((of_decide_eq_true ok).symm.trans accepted)
    unfold Verified
    rw [yes]
    exact ⟨⟨i,s,hit,fresh,found,brand,t,change,test⟩,fun atSlot keys => any_slots atSlot keys _⟩

end JsProof.Test262.ErrorIntegrity
