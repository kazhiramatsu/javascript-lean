import Test262StringIntrinsicProbe

/-! The direct construction runs after the helper. The two return
objects must be distinct. Both inherit String.prototype. Only the
second object carries the internal string data. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringIntrinsic
open Objects
open StringScripts (World)

structure Program where
  expected : Bool
  argument : StringCreation.Argument
  deriving Lean.ToExpr

def verifyResult (i : ObjectId) (h : World) :=
  decide (result.1 ≠ i) && StringMutation.stringSlot h i &&
    !StringMutation.stringSlot h result.1 &&
    decide (Lineage.contains h i 13 = some true) &&
    decide (Lineage.contains h result.1 13 = some true)

def Results (i : ObjectId) (h : World) :=
  result.1 ≠ i ∧ StringMutation.stringSlot h i = true ∧
    StringMutation.stringSlot h result.1 = false ∧ Reach h i 13 ∧ Reach h result.1 13

theorem results (ok : verifyResult i h = true) : Results i h := by
  simp only [verifyResult,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,(Lineage.contains_iff ok.1.2).mp rfl,
    (Lineage.contains_iff ok.2).mp rfl⟩

def check (p : Program) :=
  Harness.same (.flag (StringGate.supported .construct .function)) (.flag p.expected) &&
    match StringCreation.invoke after ⟨true,p.argument⟩ with
    | some (.normal (.object i),h) => verifyResult i h
    | _ => false

def Verified (p : Program) :=
  Probed ∧ p.expected = true ∧ ∃ i h,
    StringCreation.Invoked after ⟨true,p.argument⟩ (.normal (.object i),h) ∧ Results i h

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Harness.same_iff] at ok
  refine ⟨probed,(Values.Datum.flag.inj ok.1).symm,?_⟩
  have success := ok.2
  split at success
  next i h run => exact ⟨i,h,StringCreation.invoke_iff.mp run,results success⟩
  next => cases success

theorem direct :
    Verified ⟨true,.missing⟩ ∧
      StringScripts.unbox after 14 result.1 = none := by
  exact ⟨verified rfl,rfl⟩

end JsProof.Test262.StringIntrinsic
