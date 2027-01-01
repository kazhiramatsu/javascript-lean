import JModelFiles
import FlowClassLiteralSplit
import FlowClassProxyNewFile
import FlowPromiseBirthFile
import FlowPromiseFollowFile
import FlowPromiseIdentityFile
import FlowTemporalMonthFile

/-!
Keep the checked source language of object literals separate from
the wider operational judgment. Share an identical final heap and
ordered history wherever the old checker has a result. The strict
containment witness survives projection into the parsing machine.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem proxy_creation {helper} :
    ProxyCreate.Pass helper mode src ↔
      Accepted sys s ProxyCreate.lexAll ProxyCreate.parse mode src
        (ProxyCreate.NewFlow.Success helper) := by
  rw [accepted_iff, ← ProxyCreate.NewFlow.pass_iff]
  rfl

theorem promise_birth :
    PromiseBirth.Pass mode src ↔
      Accepted sys s PromiseBirth.lexAll PromiseBirth.parse mode src
        (fun p => ∃ t, PromiseBirthComposition.Trace mode p t) := by
  rw [← PromiseBirthComposition.pass_iff]
  exact execution

theorem promise_follow :
    PromiseFollow.Pass mode src ↔
      Accepted sys s PromiseFollow.lexAll PromiseFollow.parse mode src
        (fun p => ∃ t, PromiseFollowComposition.Trace mode p t) := by
  rw [← PromiseFollowComposition.pass_iff]
  exact execution

theorem promise_identity_result :
    PromiseIdentity.Pass mode src ↔
      Accepted sys s PromiseIdentity.lexAll PromiseIdentity.parse mode src
        (fun p => ∃ t, PromiseIdentityComposition.Trace p t) := by
  rw [← PromiseIdentityComposition.pass_iff]
  exact execution

theorem temporal_month :
    TemporalMonth.Pass mode src ↔
      Accepted sys s TemporalMonth.lexAll TemporalMonth.parse mode src
        (TemporalMonthComposition.File mode) := by
  rw [accepted_iff, ← TemporalMonthComposition.pass_iff]
  rfl

def LiteralResult (helper : Bool) (p : ObjectLiteral.Program) : Prop :=
  ∃ r, ObjectLiteral.LiteralFlow.Traced true helper p r ∧
    ObjectLiteral.LiteralFlow.Traced false helper p r ∧ ObjectLiteral.Executed helper p r

theorem literal_checked {helper} :
    ObjectLiteral.LiteralFlow.CheckedPass helper mode src ↔
      Accepted sys s ObjectLiteral.lexAll ObjectLiteral.parse mode src (LiteralResult helper) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,r,lex,parse,ran⟩
    have relaxed := ObjectLiteral.LiteralFlow.relax ran
    exact ⟨ts,p,lex,parse,r,ran,relaxed,ObjectLiteral.LiteralFlow.project_run relaxed⟩
  · rintro ⟨ts,p,lex,parse,r,ran,_,_⟩
    exact ⟨ts,p,r,lex,parse,ran⟩

theorem literal_gap (helper : Bool) :
    ObjectLiteral.Pass helper mode (script mode ObjectLiteral.LiteralBoundary.source) ∧
      ¬Accepted sys s ObjectLiteral.lexAll ObjectLiteral.parse mode
        (script mode ObjectLiteral.LiteralBoundary.source) (LiteralResult helper) := by
  have boundary := ObjectLiteral.LiteralFlow.strict_boundary helper mode
  exact ⟨boundary.1,fun accepted => boundary.2.2.2 (literal_checked.mpr accepted)⟩

end JsProof.JSCert.Registered.Files
