import JSourceCallPositionCause

/-!
Position the first refused probe without changing the permission policy
or resolving a repeated test by request equality. Its command index
comes from the ordered annotation of the original request list.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallVisit (Rule Probe events)
open CallOrder (atPath pathFor)
variable {s : Flow.World} {x : Flow.Val} {n : Nat} {doc : Document}
  {d : Detail} {accepts : Rule} {probe : Probe}

def Displayed (source : String) (d : Detail) : Prop :=
  match d.focus with
  | .invoke => True
  | .test cmd _ => ∃ m, loopAt source (d.probe.owner.number+1) cmd = some m

theorem trace_site (ready : Indexed source doc) (mem : d ∈ traces doc.tree n x s) :
    ∃ site, callAt source (d.probe.owner.number+1) = some site ∧ Displayed source d := by
  obtain ⟨event,h⟩ := trace_explains mem
  obtain ⟨path,args,site,slot,term,_,ran,_⟩ := ready.event event
  refine ⟨site,ran,?_⟩
  unfold Displayed
  cases mark : d.focus with
  | invoke => trivial
  | test cmd after =>
    obtain ⟨jump,hit,_⟩ := h.command mark
    obtain ⟨loop,found,_⟩ := ready.update slot term hit
    exact ⟨loop,found⟩

theorem first_site (ready : Indexed source doc) (failed : first accepts n doc.tree x s = some d) :
    ∃ site, callAt source (d.probe.owner.number+1) = some site ∧ Displayed source d :=
  trace_site ready (List.mem_of_find?_eq_some failed)

theorem scan_site (ready : Indexed source doc)
    (failed : CallVisit.scan accepts n doc.tree x s = some probe) :
    ∃ d site, first accepts n doc.tree x s = some d ∧ d.probe = probe ∧
      callAt source (probe.owner.number+1) = some site ∧ Displayed source d ∧ Explains s d := by
  obtain ⟨d,hit,rfl⟩ := scan_iff.mp failed
  obtain ⟨site,visible,exactLoop⟩ := first_site ready hit
  exact ⟨d,site,hit,rfl,visible,exactLoop,(first_explains hit).2⟩

/-- The same projection remains defined on all successfully parsed inputs,
even if no byte diagnostic is requested or if revalidation fails. -/
theorem first_tokens (accepted : CallReader.read source = some q)
    (failed : first accepts n q x s = some d) :
    ∃ path args, pathFor q (d.probe.owner.number+1) = some path ∧
      atPath q path = some (.call d.probe.owner.record.source args) ∧
      d.probe.owner.record.inputs = values x args ∧
      ∃ ts, Flow.Reader.lex source = .ok ts ∧ RawMark ts (start q path + 1) .function ∧
      ∀ cmd after, d.focus = .test cmd after →
        let base := shift q path d.probe.owner.record.source cmd
        RawMark ts base .loop ∧ RawMark ts (base+3) .x ∧ RawMark ts (base+5) .x ∧
          RawMark ts (base+6) .eq ∧ RawMark ts (base+7) .no := by
  obtain ⟨mem,explained⟩ := first_explains failed
  obtain ⟨path,args,slot,term,values,ts,lexed,fn⟩ := event_anchor accepted mem
  obtain ⟨stream,seen,proj⟩ := Parsed.stream (read_iff.mp accepted)
  cases Except.ok.inj (seen.symm.trans lexed)
  refine ⟨path,args,slot,term,values,_,seen,fn,?_⟩
  intro cmd after focus
  obtain ⟨jump,hit,_⟩ := explained.command focus
  have item := loop_marks term hit
  exact ⟨⟨projected_get proj item.keyword⟩,⟨projected_get proj item.test⟩,
    ⟨projected_get proj item.assign⟩,⟨projected_get proj item.equals⟩,
    ⟨projected_get proj item.literal⟩⟩

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.trace_site
#print axioms JsProof.JSCert.Source.CallPosition.first_site
#print axioms JsProof.JSCert.Source.CallPosition.scan_site
#print axioms JsProof.JSCert.Source.CallPosition.first_tokens
