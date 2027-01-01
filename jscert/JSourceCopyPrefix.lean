import JSourceBoxTests

/-! Inversion at a successful end of the pinned typed-array transfer
    machine. Each statement keeps the immediate successor heap and
    continuation. A throw or TypeError cannot finish at result/normal. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)


variable {S : Type} {ctx : Context} {ops : Ops S}
  {h t z : Heap S} {p q : Frame} {phase : Phase} {status : Status}

def StringCopy.Done (ctx : Context) (ops : Ops S) (h : Heap S) (p : Frame) (z : Heap S) :=
  Runs ctx ops h p ⟨.result,.normal,z⟩

theorem StringCopy.finished (run : StringCopy.Done ctx ops h (.stop phase status) z) :
    phase = .result ∧ status = .normal ∧ h = z := by
  have unique := Runs.unique run Runs.stop
  cases unique
  exact ⟨rfl,rfl,rfl⟩

theorem StringCopy.next (active : stopped p = none) (run : StringCopy.Done ctx ops h p z) :
    ∃ q t, Step ctx ops h p t q ∧ StringCopy.Done ctx ops t q z := by
  unfold StringCopy.Done at run
  cases run with
  | stop => cases active
  | next head tail => exact ⟨_,_,head,tail⟩

theorem StringCopy.jump (active : stopped p = none)
    (actionEq : action ctx ops h p = .jump q) (run : StringCopy.Done ctx ops h p z) :
    StringCopy.Done ctx ops h q z := by
  obtain ⟨next,t,head,tail⟩ := StringCopy.next active run
  rw [Step,actionEq] at head
  obtain ⟨rfl,rfl⟩ := (show next = q ∧ t = h from head)
  exact tail

theorem StringCopy.performed {α : Type} {op : Operation α} {k : α → Frame}
    (active : stopped p = none) (actionEq : action ctx ops h p = .perform op phase k)
    (run : StringCopy.Done ctx ops h p z) :
    ∃ x t, Invoked ops h op (.normal x,t) ∧ StringCopy.Done ctx ops t (k x) z := by
  obtain ⟨q,t,head,tail⟩ := StringCopy.next active run
  rw [Step,actionEq] at head
  obtain ⟨status,test,rfl⟩ := (show ∃ status, Invoked ops h op (status,t) ∧
    q = resume phase k status from head)
  cases status with
  | normal x => exact ⟨x,t,test,tail⟩
  | typeError => cases (StringCopy.finished tail).2.1
  | throwValue _ => cases (StringCopy.finished tail).2.1

theorem StringCopy.known {α : Type} {op : Operation α} {k : α → Frame} {x : α}
    (active : stopped p = none) (actionEq : action ctx ops h p = .perform op phase k)
    (test : Invoked ops h op (.normal x,t)) (run : StringCopy.Done ctx ops h p z) :
    StringCopy.Done ctx ops t (k x) z := by
  obtain ⟨y,u,other,tail⟩ := StringCopy.performed active actionEq run
  have same := Option.some.inj ((invoke_iff.mpr test).symm.trans (invoke_iff.mpr other))
  cases same
  exact tail

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.finished
#print axioms JsProof.JSCert.Source.StringCopy.next
#print axioms JsProof.JSCert.Source.StringCopy.jump
#print axioms JsProof.JSCert.Source.StringCopy.performed
#print axioms JsProof.JSCert.Source.StringCopy.known
