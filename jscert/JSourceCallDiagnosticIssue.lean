import JSourceCallDiagnosticCause

/-!
The request index starts at zero in execution order. Call IDs start at
one in syntax order. The enclosing calls run from the root toward the
owner, and exclude the owner. All entries are checked against one file.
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

structure Issue where
  requestIndex : Nat
  callId : Nat
  callee : Frame
  callers : List Parent
  reason : Reason
  deriving Repr, DecidableEq

def Issue.label (issue : Issue) := issue.reason.label
def Issue.primary (issue : Issue) := issue.reason.primary issue.callee

def explain (doc : Document) (i : Nat) (d : Detail) : Option Issue := do
  let id := d.probe.owner.number + 1
  let path ← pathFor doc.tree id
  let f ← frame doc path
  let chain ← parents doc [] path
  let why ← locateReason doc path d.probe.owner.record.source d.focus
  some ⟨i,id,f,chain,why⟩

structure Reports (source : String) (doc : Document) (x : Flow.Val) (i : Nat)
    (d : Detail) (r : Issue) : Prop where
  time : r.requestIndex = i
  id : r.callId = d.probe.owner.number+1
  term : pathFor doc.tree r.callId = some r.callee.path
  inputs : ∃ args, Anchored source doc r.callee.path d.probe.owner.record.source args r.callee ∧
    d.probe.owner.record.inputs = CallTree.values x args
  chain : Encloses source doc [] r.callee.path r.callers
  reason : r.reason.focus = d.focus
  location : Accurate source doc r.callee.path d.probe.owner.record.source r.reason

variable {d : Detail} {r : Issue}

theorem Reports.result (h : Reports source doc x i d r) (ready : Indexed source doc) :
    explain doc i d = some r := by
  obtain ⟨args,seen,_⟩ := h.inputs
  have why := (locateReason_iff ready seen.found).mpr ⟨h.reason,h.location⟩
  simp only [explain,← h.id,← h.time]
  exact Option.bind_eq_some_iff.mpr ⟨_,h.term,Option.bind_eq_some_iff.mpr
    ⟨_,seen.result ready,Option.bind_eq_some_iff.mpr
    ⟨_,h.chain.result ready,Option.bind_eq_some_iff.mpr ⟨_,why,rfl⟩⟩⟩⟩

theorem explain_total (ready : Indexed source doc)
    (h : Denial accepts doc.tree n x s i d) :
    ∃ r, explain doc i d = some r ∧ Reports source doc x i d r := by
  obtain ⟨path,args,_,id,found,values,_,_⟩ := ready.event h.first.indexed
  obtain ⟨f,_,seen⟩ := frame_total ready found
  obtain ⟨chain,_,links⟩ := parents_total (path := []) (alt := path) ready found
  obtain ⟨why,run⟩ := h.cause ready found
  obtain ⟨kind,location⟩ := (locateReason_iff ready found).mp run
  have eq := seen.path_eq
  subst path
  have ok : Reports source doc x i d ⟨i,d.probe.owner.number+1,f,chain,why⟩ :=
    ⟨rfl,rfl,id,⟨args,seen,values⟩,links,kind,location⟩
  exact ⟨_,ok.result ready,ok⟩

theorem explain_iff (ready : Indexed source doc)
    (h : Denial accepts doc.tree n x s i d) :
    explain doc i d = some r ↔ Reports source doc x i d r := by
  obtain ⟨_,run,matchSource⟩ := explain_total ready h
  exact ⟨fun eq => Option.some.inj (run.symm.trans eq) ▸ matchSource,fun ok => ok.result ready⟩

theorem Reports.valid (h : Reports source doc x i d r) (ready : Indexed source doc) :
    r.primary.Valid source := by
  obtain ⟨_,seen,_⟩ := h.inputs
  exact h.location.valid ready seen

theorem Reports.calls (h : Reports source doc x i d r) :
    r.callers.map Parent.argument = r.callee.path ∧ Linked r.callee r.callers := by
  obtain ⟨_,seen,_⟩ := h.inputs
  exact ⟨h.chain.path_eq,(h.chain.links seen).2⟩

theorem Reports.callAt (h : Reports source doc x i d r) (ready : Indexed source doc) :
    CallPosition.callAt source r.callId = some r.callee.site := by
  obtain ⟨_,seen,_⟩ := h.inputs
  rw [CallPosition.callAt,index_iff.mpr ready]
  simp only [Option.bind_some,byId,h.term]
  exact seen.site.result seen.found

theorem Reports.loopAt {b : Block} {update : Bool}
    (h : Reports source doc x i d r) (ready : Indexed source doc)
    (why : r.reason = .test j update b) :
    CallPosition.loopAt source r.callId j = some b.loop := by
  obtain ⟨_,seen,_⟩ := h.inputs
  have ok := h.location
  rw [why] at ok
  exact loopAt_iff.mpr ⟨_,_,_,_,_,ready,h.term,seen.found,
    LoopSpan.command ok,LoopSpan.seen ok⟩

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.Reports.result
#print axioms JsProof.JSCert.Source.CallDiagnostic.explain_total
#print axioms JsProof.JSCert.Source.CallDiagnostic.explain_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.Reports.valid
#print axioms JsProof.JSCert.Source.CallDiagnostic.Reports.calls
#print axioms JsProof.JSCert.Source.CallDiagnostic.Reports.callAt
#print axioms JsProof.JSCert.Source.CallDiagnostic.Reports.loopAt
