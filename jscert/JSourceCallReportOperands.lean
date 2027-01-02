import JSourceCallReportSeparation

/-!
The spans of two different actuals in the same invocation are disjoint.
This concerns occurrences of expressions, independent of their text or
values. A nested invocation as a whole intentionally coincides with its
parent's selected argument.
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

variable {u v : Span}

theorem start_token (h : Covers source doc path q u) :
    ∃ k, Anchor source doc (CallPosition.start doc.tree path) k u.start := by
  cases q with
  | input => exact ⟨_,h.1⟩
  | call p args =>
    obtain ⟨s,seen,rfl⟩ := h
    exact ⟨_,seen.opening⟩

theorem end_token (h : Covers source doc path q u) :
    ∃ idx k pos, Anchor source doc idx k pos ∧ pos + width k = u.stop ∧
      idx < CallPosition.start doc.tree path + (written q).length := by
  cases q with
  | input =>
    obtain ⟨atPosition,exactEnd⟩ := h
    exact ⟨_,_,_,atPosition,exactEnd.symm,Nat.lt_add_of_pos_right (by decide)⟩
  | call p args =>
    obtain ⟨s,seen,rfl⟩ := h
    have nonzero : 1 ≤ (written (.call p args)).length := by
      rw [written,CallReader.surface,CallReader.emit,List.length_append,
        CallReader.head,List.length_append]
      exact Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 8) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)
    refine ⟨_,_,_,seen.closing,rfl,?_⟩
    simp only [marks]
    omega

theorem gap (ready : Indexed source doc)
    (h : Anchored source doc path p args f)
    (one : f.actuals[i]? = some u) (two : f.actuals[j]? = some v) (lt : i < j) :
    u.stop ≤ v.start := by
  have a := (List.getElem?_eq_some_iff.mp one).choose
  have b := (List.getElem?_eq_some_iff.mp two).choose
  have first := List.getElem?_eq_getElem (h.actuals.size ▸ a : i < args.length)
  have second := List.getElem?_eq_getElem (h.actuals.size ▸ b : j < args.length)
  obtain ⟨_,result,atFirst⟩ := h.actuals.item first
  obtain ⟨_,other,atSecond⟩ := h.actuals.item second
  cases Option.some.inj (result.symm.trans one)
  cases Option.some.inj (other.symm.trans two)
  obtain ⟨idx,k,pos,finish,ended,limit⟩ := end_token atFirst
  obtain ⟨_,beginning⟩ := start_token atSecond
  rw [← ended]
  apply separated ready finish beginning
  rw [start_append h.found,child_start first] at limit
  rw [start_append h.found,child_start second]
  have zero (q : Code) : CallPosition.start q [] = 0 := rfl
  rw [zero] at limit ⊢
  have earlier := skip_lt first lt
  omega

theorem operands (ready : Indexed source doc)
    (h : Anchored source doc path p args f) :
    f.actuals.Pairwise fun left right => left.stop ≤ right.start := by
  rw [List.pairwise_iff_getElem]
  exact fun _ _ hi hj lt => gap ready h
    (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) lt

theorem frame_member (h : Reports source doc x i d r)
    (mem : f ∈ frames r.callers r.callee) : ∃ path p args, Anchored source doc path p args f := by
  rcases List.mem_append.mp mem with head|tail
  · obtain ⟨parent,found,rfl⟩ := List.mem_map.mp head
    obtain ⟨_,_,_,_,_,seen⟩ := h.chain.member found
    exact ⟨_,_,_,seen⟩
  · cases List.mem_singleton.mp tail
    obtain ⟨_,seen,_⟩ := h.inputs
    exact ⟨_,_,_,seen⟩

theorem arguments_disjoint (outcome : diagnose source accepts = .denied r)
    (mem : f ∈ frames r.callers r.callee) :
    f.actuals.Pairwise fun left right => left.stop ≤ right.start := by
  obtain ⟨_,ready,_,_,seen⟩ := denied_iff.mp outcome
  obtain ⟨_,_,_,found⟩ := frame_member seen mem
  exact operands ready found

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.start_token
#print axioms JsProof.JSCert.Source.CallReport.end_token
#print axioms JsProof.JSCert.Source.CallReport.gap
#print axioms JsProof.JSCert.Source.CallReport.operands
#print axioms JsProof.JSCert.Source.CallReport.frame_member
#print axioms JsProof.JSCert.Source.CallReport.arguments_disjoint
