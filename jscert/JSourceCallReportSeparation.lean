import JSourceCallDiagnosticExecution

/-!
A call may contain another call in an actual argument. Its function
expression, however, ends before that argument and before every nested
call in the argument. This yields pairwise disjoint declaration ranges
throughout the diagnostic, including for duplicate functions.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReport
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition CallDiagnostic
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}
variable {f g : CallDiagnostic.Frame} {r : Issue} {chain : List Parent} {d : Detail}

open CallOrder (call_path root_path)
variable {p' : Pipe.Package} {args' : List Code}

theorem start_append (h : atPath q path = some child) (alt : List Nat) :
    CallPosition.start q (path ++ alt) =
      CallPosition.start q path + CallPosition.start child alt := by
  induction path generalizing q with
  | nil =>
    cases h
    rw [List.nil_append,CallPosition.start,CallPosition.start,before,List.length_nil,Nat.zero_add]
  | cons i rest ih =>
    cases q with
    | input => cases h
    | call p args =>
      rw [call_path] at h
      obtain ⟨_,found,descendant⟩ := Option.bind_eq_some_iff.mp h
      rw [List.cons_append,child_start found,child_start found,ih descendant]
      omega

theorem later_slot (parent : atPath doc.tree path = some (.call p args))
    (descendant : atPath doc.tree (path ++ i :: alt) = some (.call p' args')) :
    (marks doc.tree path p args).arguments <
      (marks doc.tree (path ++ i :: alt) p' args').opening := by
  have size : 8 ≤ (CallReader.head p.cmds).length := by
    rw [CallReader.head,List.length_append]
    exact Nat.le_add_right 8 _
  rw [path_append,parent,Option.bind_some,call_path] at descendant
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp descendant
  simp only [marks,start_append parent,child_start hit]
  omega

theorem later_expression (ready : Indexed source doc)
    (parent : Anchored source doc path p args f)
    (descendant : Anchored source doc (path ++ i :: alt) p' args' g) :
    f.function.stop < g.call.start ∧ f.function.stop < g.function.start := by
  have earlier := (parent.valid ready).2.2.2.2
  have later := (descendant.valid ready).2.2.2.1
  have gap := ready.ordered (later_slot parent.found descendant.found)
    parent.site.arguments descendant.site.opening
  have lt : f.function.stop < g.call.start := Nat.lt_of_le_of_lt earlier gap
  exact ⟨lt,Nat.lt_trans lt later⟩

def frames (chain : List Parent) (leaf : CallDiagnostic.Frame) := chain.map Parent.caller ++ [leaf]

theorem declarations (ready : Indexed source doc)
    (h : Encloses source doc path alt chain)
    (target : Anchored source doc (path ++ alt) p args f) :
    (frames chain f).Pairwise fun a b => a.function.stop < b.function.start := by
  induction h with
  | root => simp [frames]
  | @step path i rest pkg children g outer here more ih =>
    rw [frames,List.map_cons,List.cons_append,List.pairwise_cons]
    refine ⟨?_,ih (by rw [List.append_assoc]; exact target)⟩
    intro frame mem
    rcases List.mem_append.mp mem with item|last
    · obtain ⟨parent,inChain,rfl⟩ := List.mem_map.mp item
      obtain ⟨before,_,_,_,_,seen⟩ := more.member inChain
      rw [List.append_assoc] at seen
      exact (later_expression ready here (alt := before) seen).2
    · cases List.mem_singleton.mp last
      exact (later_expression ready here target).2

theorem declarations_disjoint (outcome : diagnose source accepts = .denied r) :
    (frames r.callers r.callee).Pairwise fun a b => a.function.stop < b.function.start := by
  obtain ⟨doc,ready,d,_,seen⟩ := denied_iff.mp outcome
  obtain ⟨_,anchor,_⟩ := seen.inputs
  exact declarations ready seen.chain anchor

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.start_append
#print axioms JsProof.JSCert.Source.CallReport.later_slot
#print axioms JsProof.JSCert.Source.CallReport.later_expression
#print axioms JsProof.JSCert.Source.CallReport.declarations
#print axioms JsProof.JSCert.Source.CallReport.declarations_disjoint
