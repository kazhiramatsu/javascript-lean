import FlowClassStringCompareConstruct

/-! The same VM driver serves both methods. Only the localized call
    has a host observation premise, attached to the receiver used here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseChecks.CasesFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain Converted conversion_iff invokePlan invoke_iff)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
variable {x y : Text} {i : Nat} {h t : World}

def runLoop (mode : Bool) (p : Loop) : Code Unit :=
  (source mode p).bind fun s =>
  (chain s p.expected).bind fun _ =>
    walk s p.expected 0 s.length

def LoopTrace (mode : Bool) (p : Loop) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (runLoop mode p) (start mode))
    (Flow.VM.start (.done ()) t)

theorem loop_iff {mode p} :
    LoopTrace mode p ↔
    ∃ x z a b c d, Sourced mode p x z ∧ Measured x p.expected ∧
      Missing z x "index" a ∧ Missing a p.expected "index" b ∧
      Missing b x "input" c ∧ Missing c p.expected "input" d ∧
      Iterations x p.expected 0 := by
  constructor
  · rintro ⟨t,ok⟩
    rw [Flow.VM.execution_iff,runLoop,Runs.bind_iff] at ok
    obtain ⟨x,z,call,rest⟩ := ok
    obtain ⟨_,d,look,ran⟩ := Runs.bind_iff.mp rest
    obtain ⟨sz,a,b,c,l,m,n,o⟩ := chain_iff.mp look
    exact ⟨x,z,a,b,c,d,source_iff.mp call,sz,l,m,n,o,(walk_all.mp ran).1⟩
  rintro ⟨x,z,a,b,c,d,call,sz,l,m,n,o,iter⟩
  exact ⟨d,Flow.VM.execution_iff.mpr (.bind (source_iff.mpr call) (.bind
    (chain_iff.mpr ⟨sz,a,b,c,l,m,n,o⟩) (walk_all.mpr ⟨iter,rfl⟩)))⟩

theorem plain_loop {p} : LoopTrace false p ↔ p.Passed := by
  rw [loop_iff]
  constructor
  · rintro ⟨x,z,a,b,c,d,⟨v,h,r,t,u,read,box,method,call⟩,rest⟩
    exact ⟨v,h,r,t,u,x,a,b,c,d,read,box,method,z,call,rest⟩
  rintro ⟨v,h,r,t,u,x,a,b,c,d,read,box,method,z,call,rest⟩
  exact ⟨x,z,a,b,c,d,⟨v,h,r,t,u,read,box,method,call⟩,rest⟩

theorem locale_loop {p} : LoopTrace true p ↔ StringLocaleFields.Looped p := by
  rw [loop_iff]
  constructor
  · rintro ⟨x,z,a,b,c,d,⟨v,h,r,t,u,read,box,method,call⟩,rest⟩
    exact ⟨v,h,r,t,u,x,a,b,c,d,read,box,method,z,call.1,call.2,rest⟩
  rintro ⟨v,h,r,t,u,x,a,b,c,d,read,box,method,z,call,obs,rest⟩
  exact ⟨x,z,a,b,c,d,⟨v,h,r,t,u,read,box,method,call,obs⟩,rest⟩

end JsProof.Test262.StringCaseChecks.CasesFlow
