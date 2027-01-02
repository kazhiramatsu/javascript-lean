import FlowClassStringTrimAgain
import Test262StringTrimBox

/-! The borrowed path resolves the method and call before evaluating the argument. Direct syntax first evaluates the receiver and then looks up trim. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimBox.BoxFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open StringTrim (initial trim)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff again again_iff readback_iff compare_iff)
open StringCreation.CreationFlow (call call_iff)

def create (x : StringCreation.Invocation) : Code V :=
  (call x).bind fun
  | .normal v => .done v
  | _ => .blocked "receiver construction failed"

theorem create_iff {x h v t} :
    Runs machine (create x) h v t ↔ StringCreation.Invoked h x (.normal v,t) := by
  rw [create,Runs.bind_iff]
  constructor
  · rintro ⟨(a|_|_),_,made,next⟩ <;> cases next
    exact call_iff.mp made
  intro made
  exact ⟨_,_,call_iff.mpr made,.done⟩

def receiver (p : Program) : Code V :=
  if p.borrowed then borrow.bind fun _ => create p.make
  else (create p.make).bind fun v => (resolve trim v).bind fun _ => .done v

theorem receiver_iff {p v t} : Runs machine (receiver p) initial v t ↔ Prepared p v t := by
  rw [receiver]
  constructor
  · intro ran
    cases mode : p.borrowed <;> rw [mode] at ran
    · obtain ⟨x,u,made,next⟩ := Runs.bind_iff.mp ran
      obtain ⟨_,_,read,done⟩ := Runs.bind_iff.mp next
      cases done
      exact .direct mode (create_iff.mp made) (resolve_iff.mp read)
    obtain ⟨_,_,took,made⟩ := Runs.bind_iff.mp ran
    exact .borrowed mode (borrow_iff.mp took) (create_iff.mp made)
  intro ok
  cases ok with
  | borrowed active took made =>
    rw [ite_eq_left active]
    exact .bind (borrow_iff.mpr took) (create_iff.mpr made)
  | direct bare made read =>
    rw [bare]
    exact .bind (create_iff.mpr made) (.bind (resolve_iff.mpr read) .done)

theorem prepared_iff {p v t} : prepare p = some (v,t) ↔ Prepared p v t := by
  refine ⟨prepared,?_⟩
  intro ok
  rw [prepare]
  cases ok with
  | borrowed active took made =>
    rw [ite_eq_left active,loan_iff.mpr took]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [StringCreation.invoke_iff.mpr made]
    rfl
  | direct bare made read =>
    rw [bare,ite_eq_right (by decide),StringCreation.invoke_iff.mpr made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [RegExpActions.AdvanceFlow.located.mpr read]
    rfl

end JsProof.Test262.StringTrimBox.BoxFlow
