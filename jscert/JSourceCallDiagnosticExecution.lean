import JSourceCallDiagnostic

/-!
The original JSCert expression is executed without a policy. Its final
heap contains the function object and the argument record corresponding
to each displayed call. The checked Flow run is a different judgment,
which cannot finish in the denied case.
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

open Typed.Invariant.Control (St)
variable {post : St} {r : Issue} {e e' : Event} {f : Frame}

abbrev Evaluated (cfg : Concrete.Input) (q : Code) (post : St) :=
  CallTree.Evaluated cfg Typed.F.state_initial_0 Binding.caller 1 q receiver post

def Recorded (source : String) (doc : Document) (post : St) (f : Frame) (e : Event) :=
  CallVisit.Linked doc.tree 1 receiver post e ∧
  pathFor doc.tree (e.number+1) = some f.path ∧
  ∃ args, Anchored source doc f.path e.record.source args f ∧
    e.record.inputs = CallTree.values receiver args

theorem recorded_unique (one : Recorded source doc post f e)
    (two : Recorded source doc post f e') : e = e' :=
  CallVisit.by_number one.1.numbered two.1.numbered
    (Nat.succ.inj (CallOrder.path_injective one.2.1 two.2.1))

theorem recorded (seen : Anchored source doc path p args f)
    (done : Evaluated cfg doc.tree post) :
    ∃ e, Recorded source doc post f e := by
  obtain ⟨id,label⟩ := (CallOrder.has_label _ _).mpr ⟨_,_,seen.found⟩
  obtain ⟨e,member,rfl⟩ := CallOrder.path_event 1 receiver label
  obtain ⟨route,inputs,id,term,values⟩ := CallOrder.event_path member
  cases Option.some.inj (label.symm.trans id)
  have same := Tree.call.inj (Option.some.inj (seen.found.symm.trans term))
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨_,CallVisit.present done member,seen.path_eq ▸ label,
    args,by rw [seen.path_eq]; exact seen,values⟩

theorem approval (cfg : Concrete.Input) :
    diagnose source accepts = .approved y ↔
      ∃ doc post, Indexed source doc ∧
        CallReader.Returns cfg Typed.F.state_initial_0 Binding.caller source post y ∧
        (∀ out, CallReader.Executes cfg Typed.F.state_initial_0 Binding.caller source out ↔
          out.val = DefaultCall.answer post y) ∧ Permitted accepts doc.tree y := by
  rw [approved_iff]
  constructor
  · rintro ⟨doc,ready,ran⟩
    obtain ⟨post,_,result,all,_⟩ :=
      CallReader.actual cfg CallReader.global (CallReader.read_iff.mpr ready.tree)
    have eq := Except.ok.inj (runs_iff.mp ran).2.1
    subst y
    exact ⟨_,_,ready,result,all,ran⟩
  · rintro ⟨_,_,ready,_,_,ran⟩
    exact ⟨_,ready,ran⟩

theorem refusal (cfg : Concrete.Input) :
    diagnose source accepts = .denied r ↔
      ∃ doc post d, Indexed source doc ∧
        Denial accepts doc.tree 1 receiver (world doc.tree) r.requestIndex d ∧
        Reports source doc receiver r.requestIndex d r ∧
        CallReader.Returns cfg Typed.F.state_initial_0 Binding.caller source post
          (CallTree.value receiver doc.tree) ∧
        (∀ out, CallReader.Executes cfg Typed.F.state_initial_0 Binding.caller source out ↔
          out.val = DefaultCall.answer post (CallTree.value receiver doc.tree)) ∧
        Recorded source doc post r.callee d.probe.owner ∧
        (∀ parent ∈ r.callers, ∃ e, Recorded source doc post parent.caller e) ∧
        (∀ reply t, ¬ Runs accepts doc.tree reply t) := by
  rw [denied_iff]
  constructor
  · rintro ⟨doc,ready,d,bad,located⟩
    obtain ⟨post,done,result,all,_⟩ :=
      CallReader.actual cfg CallReader.global (CallReader.read_iff.mpr ready.tree)
    refine ⟨_,_,_,ready,bad,located,result,all,
      ⟨CallVisit.present done bad.first.indexed,?_,located.inputs⟩,?_,?_⟩
    · rw [← located.id]; exact located.term
    · intro parent mem
      obtain ⟨_,_,_,_,_,anchor⟩ := located.chain.member mem
      exact recorded anchor done
    · exact (CallVisit.no_run_iff 1).mpr ⟨_,CallOrder.first_iff.mpr bad.first⟩
  · rintro ⟨_,_,_,ready,bad,located,_⟩
    exact ⟨_,ready,_,bad,located⟩

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.recorded_unique
#print axioms JsProof.JSCert.Source.CallDiagnostic.recorded
#print axioms JsProof.JSCert.Source.CallDiagnostic.approval
#print axioms JsProof.JSCert.Source.CallDiagnostic.refusal
