import Test262AsyncSpreadBoundary
import Test262AsyncSpreadParse

/-!
A certificate binds one complete body, its activated harness and exact source in each Script mode. Its postcondition includes both queues, all yielded records, observer acceptance, private method selection and the minimum replay budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
abbrev parse := Read.program

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes helper

theorem pass {header body source : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p) (ok : p.check helper = true)
    (strict : Bool) : Pass helper strict (script strict source) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,Program.check_iff.mp ok⟩

theorem Pass.checked {helper strict : Bool} {effective : String}
    (ok : Pass helper strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.check helper = true := by
  obtain ⟨ts,p,lexed,parsed,done⟩ := ok
  exact ⟨ts,p,lexed,parsed,Program.check_iff.mpr done⟩

theorem Pass.evidence {helper strict : Bool} {effective : String}
    (ok : Pass helper strict effective) :
    ∃ ts p first last jobs, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      p.compareHelper = helper ∧ AsyncDelegate.select p.form = some p.form.selection ∧
      AsyncEdge.Execution p.driver first jobs last ∧ Post p first last jobs ∧
      ∀ fuel, p.driver.run fuel = some last ↔ p.scene.order.length ≤ fuel := by
  obtain ⟨ts,p,lexed,parsed,done⟩ := ok
  obtain ⟨_,_,_,steps,post,budget⟩ := done.execution
  exact ⟨ts,p,_,_,_,lexed,parsed,done.1,AsyncDelegate.selected p.form,steps,post,budget⟩

end JsProof.Test262.AsyncSpread
