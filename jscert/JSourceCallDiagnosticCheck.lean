import JSourceCallDiagnosticIssue

/-!
No source location is released for an unchecked document. Given a
validated document, the explanation is total for every denied request,
so the fallback branch is unreachable.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallDiagnostic
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}

inductive Verdict where
  | unsupported
  | approved (result : Flow.Val)
  | denied (issue : Issue)
  deriving Repr, DecidableEq

def Verdict.label : Verdict → String
  | .unsupported => "Source or byte positions could not be verified"
  | .approved _ => "All requests permitted"
  | .denied issue => issue.label

def checkDocument (accepts : Rule) (n : Nat) (x : Flow.Val) (s : Flow.World)
    (doc : Document) : Verdict :=
  match select accepts n doc.tree x s with
  | none => .approved (CallTree.value x doc.tree)
  | some (i,d) =>
    match explain doc i d with
    | none => .unsupported
    | some r => .denied r

variable {d : Detail} {r : Issue}

theorem complete (ready : Indexed source doc) :
    checkDocument accepts n x s doc ≠ .unsupported := by
  unfold checkDocument
  cases h : select accepts n doc.tree x s with
  | none => nofun
  | some pair =>
    obtain ⟨i,d⟩ := pair
    obtain ⟨_,run,_⟩ := explain_total ready (select_sound h)
    simp [run]

theorem approved_document :
    checkDocument accepts n x s doc = .approved y ↔
      CallVisit.scan accepts n doc.tree x s = none ∧ y = CallTree.value x doc.tree := by
  rw [← select_none]
  unfold checkDocument
  cases h : select accepts n doc.tree x s with
  | none => exact ⟨fun eq => ⟨rfl,(Verdict.approved.inj eq).symm⟩,fun eq => eq.2 ▸ rfl⟩
  | some pair =>
    obtain ⟨i,d⟩ := pair
    dsimp only
    cases explain doc i d <;> simp

def Violation (source : String) (doc : Document) (accepts : Rule)
    (n : Nat) (x : Flow.Val) (s : Flow.World) (r : Issue) : Prop :=
  ∃ d, Denial accepts doc.tree n x s r.requestIndex d ∧ Reports source doc x r.requestIndex d r

theorem denied_document (ready : Indexed source doc) :
    checkDocument accepts n x s doc = .denied r ↔ Violation source doc accepts n x s r := by
  unfold checkDocument
  constructor
  · intro result
    cases run : select accepts n doc.tree x s with
    | none => rw [run] at result; cases result
    | some pair =>
      obtain ⟨i,d⟩ := pair
      have h := select_sound run
      obtain ⟨issue,out,located⟩ := explain_total ready h
      simp only [run,out,Verdict.denied.injEq] at result
      subst issue
      rw [← located.time] at h located
      exact ⟨d,h,located⟩
  · rintro ⟨d,h,whereAt⟩
    simp only [select_iff.mpr h,whereAt.result ready]

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.complete
#print axioms JsProof.JSCert.Source.CallDiagnostic.approved_document
#print axioms JsProof.JSCert.Source.CallDiagnostic.denied_document
