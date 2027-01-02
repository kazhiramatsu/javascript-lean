import FlowCaseBlockRun
import FlowTryFlowRun

/-! Reuse the lexical switch machine for protected switches. Preserve
    the selected suffix, or the exact failure of a case expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.CaseBlockComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open CaseBlock (Clause)
variable {S A B V : Type} {s t : S} {cs fb : List (Clause A B)} {v : V}
  {test : Test S A V} {body : Arm S B V} {r : TryFlow.Result V}

theorem thrown {a : A} {b : B} (hit : Trace (test a) s (.error v) t) :
    Trace (select test ((some a,b)::cs) fb) s (.error v) t := by
  rw [select,bind_iff]
  exact ⟨_,_,hit,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem deferred {b : B} {answer} :
    Trace (select test ((none,b)::cs) fb) s answer t ↔
      Trace (select test cs ((none,b)::cs)) s answer t := Iff.rfl

theorem break_unlabelled {a : Option A} {b : B} {slot : Option V}
    (exit : Trace (body b) s (.stop none slot) t) :
    Trace (fall body ((a,b)::cs) v) s (.normal (some (slot.getD v))) t := by
  rw [fall,bind_iff]; exact ⟨_,_,exit,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem stages : Trace (run v test body cs) s r t ↔
    (∃ fault, Trace (select test cs []) s (.error fault) t ∧ .thrown fault = r) ∨
    ∃ suffix mid, Trace (select test cs []) s (.ok suffix) mid ∧ Trace (fall body suffix v) mid r t := by
  rw [run,bind_iff]
  constructor
  · rintro ⟨choice,mid,selected,rest⟩
    cases choice with
    | error fault =>
      obtain ⟨rfl,rfl⟩ := done_iff.mp rest
      exact .inl ⟨_,selected,rfl⟩
    | ok => exact .inr ⟨_,_,selected,rest⟩
  · rintro (⟨fault,selected,rfl⟩ | ⟨suffix,mid,selected,rest⟩)
    · exact ⟨_,_,selected,done_iff.mpr ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,selected,rest⟩

end JsProof.Test262.CaseBlockComposition
