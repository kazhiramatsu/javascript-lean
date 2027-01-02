import FlowClassStringComparePair

/-! A boxed receiver requires its own conversion followed by wrapper
    allocation, method resolution and a separate casing conversion. -/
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

open StringScripts.StringFlow (operand operand_effect basic basic_effect)
open StringCalls.ArgumentFlow (asText asText_effect methods)
open StringCalls (remember)
open Flow.UnicodeSchedule (applyCase)

def create (e : StringScripts.Argument) : Code V :=
  (operand e).bind fun arg =>
  (asText arg).bind fun
    | .normal s => basic (.boxed (.datum (.text s)))
    | _ => .blocked "wrapper conversion did not return normally"

theorem create_iff {e v} : Runs machine (create e) h v t ↔ Constructed h e v t := by
  rw [create,Flow.Linear.joined]
  constructor
  · rintro ⟨arg,u,read,run⟩
    rw [operand_effect] at read
    obtain ⟨(_|_|_),z,converted,alloc⟩ := Flow.Linear.joined.mp run
    · rw [asText_effect] at converted
      exact ⟨arg,u,_,z,read,Strings.coerce_iff.mp converted,
        (basic_effect ..).symm.trans (Flow.Linear.runs_iff.mp alloc)⟩
    all_goals cases alloc
  rintro ⟨arg,u,s,z,read,converted,alloc⟩
  exact ⟨arg,u,(operand_effect ..).trans read,
    .bind (Flow.Linear.runs_iff.mpr ((asText_effect ..).trans (Strings.coerce_iff.mpr converted)))
      (Flow.Linear.runs_iff.mpr ((basic_effect ..).trans alloc))⟩

def source (mode : Bool) (p : Loop) : Code Text :=
  (register p.name (.plain p.source)).bind fun _ =>
  (create (.name p.name)).bind fun r =>
  (resolve (target mode p.direction) r).bind fun _ =>
  (applyCase methods StringCalls.ops (domain mode) p.direction r).bind fun
    | .ok s => .done s
    | .error _ => .blocked "expected a normal casing result"

def Sourced (mode : Bool) (p : Loop) (x : Text) (z : World) :=
  ∃ v h r t u, StringScripts.evaluate p.source (start mode) = some (v,h) ∧
    Constructed (remember p.name v h) (.name p.name) r t ∧
    StringMethodLoan.Resolved (target mode p.direction) t r u ∧
    Converted mode p.direction r u x z

theorem source_iff {mode p} :
    Runs machine (source mode p) (start mode) x t ↔ Sourced mode p x t := by
  rw [source,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,save,cont⟩
    obtain ⟨v,h,read,rfl⟩ := register_iff.mp save
    obtain ⟨r,w,box,cont⟩ := Runs.bind_iff.mp cont
    obtain ⟨_,u,met,cont⟩ := Runs.bind_iff.mp cont
    obtain ⟨(_|_),_,done,last⟩ := Runs.bind_iff.mp cont <;> cases last
    exact ⟨v,h,r,w,u,read,create_iff.mp box,resolve_iff.mp met,conversion_iff.mp done⟩
  rintro ⟨v,h,r,w,u,read,box,met,done⟩
  exact ⟨_,_,register_iff.mpr ⟨v,h,read,rfl⟩,.bind (create_iff.mpr box)
    (.bind (resolve_iff.mpr met) (.bind (conversion_iff.mpr done) .done))⟩

end JsProof.Test262.StringCaseChecks.CasesFlow
