import JSourceCallReportPreview

/-!
The primary underline always begins on an actual token in the file.
It starts at the opening parenthesis of the call or at the x in a loop
condition. It cannot start in whitespace or be empty.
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

theorem opening_byte (seen : Reports source doc x i d r) :
    (bytes source)[r.primary.start]? =
      some (match r.reason with | .invoke => '(' | .test .. => 'x') := by
  obtain ⟨args,anchor,_⟩ := seen.inputs
  have reason := seen.location
  unfold Issue.primary
  cases kind : r.reason with
  | invoke =>
    have h : ((bytes source).drop r.callee.site.opening).take 1 = ['('] := by
      rcases anchor.site.opening.spells with ok|⟨impossible,_⟩
      · exact ok
      · cases impossible
    have first := congrArg List.head? h
    rw [List.head?_take,List.head?_drop] at first
    exact first
  | test cmd after block =>
    rw [kind] at reason
    have h : ((bytes source).drop block.loop.test).take 1 = ['x'] := by
      rcases (LoopSpan.seen reason).test.spells with ok|⟨impossible,_⟩
      · exact ok
      · cases impossible
    have first := congrArg List.head? h
    rw [List.head?_take,List.head?_drop] at first
    exact first

theorem first_visible (outcome : diagnose source accepts = .denied r) :
    (preview source r.primary).selected.head? =
      some (match r.reason with | .invoke => '(' | .test .. => 'x') := by
  obtain ⟨_,ready,_,_,seen⟩ := denied_iff.mp outcome
  have limit := (seen.valid ready).1
  have head := opening_byte seen
  rw [← List.head?_drop] at head
  obtain ⟨rest,h⟩ := List.head?_eq_some_iff.mp head
  dsimp only [preview]
  rw [List.head?_take,ite_eq_right (Nat.ne_of_gt (Nat.sub_pos_of_lt limit)),h]
  cases r.reason <;> rfl

theorem underlined (outcome : diagnose source accepts = .denied r) :
    let p := preview source r.primary
    0 < (expandTabs p.selected).length ∧ p.wave.toList.length ≤ p.text.toList.length ∧
    p.wave.toList[(expandTabs p.left).length]? = some '~' := by
  let p := preview source r.primary
  have first : 0 < p.selected.length := by
    obtain ⟨_,h⟩ := List.head?_eq_some_iff.mp (first_visible outcome)
    change 0 < (preview source r.primary).selected.length
    rw [h,List.length_cons]
    exact Nat.succ_pos _
  have positive := Nat.lt_of_lt_of_le first (expansion_size p.selected)
  obtain ⟨len,bound⟩ := wave_bounds p
  refine ⟨positive,len.symm ▸ bound,?_⟩
  simp only [Preview.wave,String.toList_ofList]
  rw [List.getElem?_append_right (by simp),
    List.length_replicate,Nat.sub_self]
  exact List.getElem?_replicate_of_lt positive

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.opening_byte
#print axioms JsProof.JSCert.Source.CallReport.first_visible
#print axioms JsProof.JSCert.Source.CallReport.underlined
