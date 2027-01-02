import JSourceCallDiagnosticCheck
import JSourceCallReaderExecution

/-!
Public entry point. Supply the original expression and a policy on Flow
requests and worlds. The shared initial context fixes the global receiver
at location 21 and the first free index at 1. The monitor sees the Flow
world of the compiled module. This is distinct from the JSCert heap.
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

def receiver : Flow.Val := .object 21
def world (q : Code) : Flow.World := (CallTree.moduleFor q).initial

def diagnose (source : String) (accepts : Rule) : Verdict :=
  match index source with
  | none => .unsupported
  | some doc => checkDocument accepts 1 receiver (world doc.tree) doc

def Runs (accepts : Rule) (q : Code) (reply : Flow.Reply) (t : Flow.World) :=
  Flow.Runs (Flow.system (CallTree.moduleFor q) (CallVisit.permission accepts))
    (CallTree.program q receiver) (world q) reply t

abbrev Permitted (accepts : Rule) (q : Code) (y : Flow.Val) :=
  Runs accepts q (.ok y) (world q)

def Refusal (source : String) (accepts : Rule) (r : Issue) :=
  ∃ doc, Indexed source doc ∧ Violation source doc accepts 1 receiver (world doc.tree) r

variable {r : Issue} {reply : Flow.Reply} {t : Flow.World}

theorem indexed (ready : Indexed source doc) :
    diagnose source accepts = checkDocument accepts 1 receiver (world doc.tree) doc := by
  rw [diagnose,index_iff.mpr ready]

theorem unsupported_iff :
    diagnose source accepts = .unsupported ↔ ¬ ∃ doc, Indexed source doc := by
  constructor
  · rintro unsupported ⟨doc,ready⟩
    exact complete ready ((indexed ready).symm.trans unsupported)
  · intro missing
    unfold diagnose
    cases h : index source with
    | none => rfl
    | some doc => exact False.elim (missing ⟨doc,index_iff.mp h⟩)

theorem runs_iff :
    Runs accepts q reply t ↔
      CallVisit.scan accepts 1 q receiver (world q) = none ∧
      reply = .ok (CallTree.value receiver q) ∧ t = world q :=
  CallVisit.scan_iff 1

theorem approved_iff :
    diagnose source accepts = .approved y ↔
      ∃ doc, Indexed source doc ∧ Permitted accepts doc.tree y := by
  simp only [Permitted,runs_iff,Except.ok.injEq, and_true]
  constructor
  · intro outcome
    cases h : index source with
    | none => rw [diagnose,h] at outcome; cases outcome
    | some doc =>
      have ready := index_iff.mp h
      exact ⟨_,ready,approved_document.mp ((indexed ready).symm.trans outcome)⟩
  · rintro ⟨doc,ready,admitted⟩
    exact (indexed ready).trans (approved_document.mpr admitted)

theorem denied_iff :
    diagnose source accepts = .denied r ↔ Refusal source accepts r := by
  constructor
  · intro outcome
    cases h : index source with
    | none => rw [diagnose,h] at outcome; cases outcome
    | some doc =>
      have ready := index_iff.mp h
      exact ⟨_,ready,(denied_document ready).mp ((indexed ready).symm.trans outcome)⟩
  · rintro ⟨doc,ready,bad⟩
    exact (indexed ready).trans ((denied_document ready).mpr bad)

theorem blocked_iff :
    (∃ r, diagnose source accepts = .denied r) ↔
      ∃ doc, Indexed source doc ∧ ∀ reply t, ¬ Runs accepts doc.tree reply t := by
  constructor
  · rintro ⟨r,denied⟩
    obtain ⟨doc,ready,d,h,_⟩ := denied_iff.mp denied
    exact ⟨_,ready,(CallVisit.no_run_iff 1).mpr ⟨_,CallOrder.first_iff.mpr h.first⟩⟩
  · rintro ⟨doc,ready,blocked⟩
    cases run : diagnose source accepts with
    | unsupported => exact False.elim (unsupported_iff.mp run ⟨_,ready⟩)
    | approved y =>
      have h := approved_document.mp ((indexed ready).symm.trans run)
      exact False.elim (blocked (.ok y) _ (runs_iff.mpr ⟨h.1,congrArg Except.ok h.2,rfl⟩))
    | denied r => exact ⟨r,rfl⟩

theorem refused_unique {other : Issue} (h : Refusal source accepts r)
    (h' : Refusal source accepts other) : r = other :=
  Verdict.denied.inj ((denied_iff.mpr h).symm.trans (denied_iff.mpr h'))

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.indexed
#print axioms JsProof.JSCert.Source.CallDiagnostic.unsupported_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.runs_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.approved_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.denied_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.blocked_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.refused_unique
