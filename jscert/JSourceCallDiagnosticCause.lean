import JSourceCallDiagnosticProbe

/-!
Reason codes and human-readable labels. A denied invocation points to the
call expression. A denied loop check points to its condition and supplies
the containing loop and update separately. The policy is an admission
check and does not describe a thrown JavaScript exception.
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

inductive Reason where
  | invoke
  | test (command : Nat) (afterUpdate : Bool) (area : Block)
  deriving Repr, DecidableEq

def Reason.label : Reason → String
  | .invoke => "Function call denied"
  | .test _ false _ => "Initial loop test denied"
  | .test _ true _ => "Loop test after update denied"

def Reason.primary (callee : Frame) : Reason → Span
  | .invoke => callee.call
  | .test _ _ area => area.condition

def Reason.focus : Reason → Focus
  | .invoke => .invoke
  | .test i update _ => .test i update

def locateReason (doc : Document) (path : List Nat) (p : Pipe.Package) : Focus → Option Reason
  | .invoke => some .invoke
  | .test i after => (block doc path p i).map (.test i after)

def Accurate (source : String) (doc : Document) (path : List Nat) (p : Pipe.Package) :
    Reason → Prop
  | .invoke => True
  | .test i _ b => LoopSpan source doc path p i b

variable {reason : Reason} {d : Detail} {focus : Focus} {f : Frame}

theorem locateReason_iff (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) :
    locateReason doc path p focus = some reason ↔
      reason.focus = focus ∧ Accurate source doc path p reason := by
  cases focus with
  | invoke => cases reason <;> simp [locateReason,Reason.focus,Accurate]
  | test j after =>
    cases reason <;> simp [locateReason,Reason.focus,Accurate,Option.map_eq_some_iff,
      block_iff ready found]
    constructor
    · rintro ⟨_,_,rfl,rfl,rfl⟩
      exact ⟨⟨rfl,rfl⟩,by assumption⟩
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨_,h,rfl,rfl,rfl⟩

theorem Accurate.valid (h : Accurate source doc path p reason) (ready : Indexed source doc)
    (seen : Anchored source doc path p args f) : (reason.primary f).Valid source := by
  cases reason with
  | invoke => exact (seen.valid ready).1
  | test => exact (LoopSpan.valid h ready).2.1

theorem Denial.explains (h : Denial accepts q n x s i d) : Explains s d :=
  (trace_explains (List.mem_of_getElem? h.exact_test)).2

theorem Denial.cause (h : Denial accepts doc.tree n x s i d)
    (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call d.probe.owner.record.source args)) :
    ∃ r, locateReason doc path d.probe.owner.record.source d.focus = some r := by
  cases kind : d.focus with
  | invoke => exact ⟨.invoke,rfl⟩
  | test j after =>
    obtain ⟨jump,hit,_⟩ := h.explains.command kind
    obtain ⟨area,run,_⟩ := block_total ready found hit
    exact ⟨.test j after area,congrArg (Option.map _) run⟩

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.locateReason_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.Accurate.valid
#print axioms JsProof.JSCert.Source.CallDiagnostic.Denial.explains
#print axioms JsProof.JSCert.Source.CallDiagnostic.Denial.cause
