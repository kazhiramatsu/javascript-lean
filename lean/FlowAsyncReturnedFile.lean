import FlowAsyncReturnedProgram

/-! Keep the header, effective mode and exact lexer result in the
    statement presented to the Test262 replay. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncReturned.lexAll strict effective ts ∧
    AsyncReturned.parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncReturned.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,lex,parse,h⟩; exact ⟨ts,p,lex,parse,success_iff.mp h⟩
  · rintro ⟨ts,p,lex,parse,h⟩; exact ⟨ts,p,lex,parse,success_iff.mpr h⟩

theorem pass {header body source : String} {ts : AsyncReturned.Tokens} {p : AsyncReturned.Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncReturned.lexAll body = .ok ts) (parsed : AsyncReturned.parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict source) :=
  ⟨ts,p,lexedWith AsyncReturned.lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem Pass.effects {strict : Bool} {effective : String} (h : Pass strict effective) :
    ∃ ts p c js s, LexedWith AsyncReturned.lexAll strict effective ts ∧
      AsyncReturned.parse ts = some p ∧ Trace p c js s ∧ AsyncReturned.Evidence p c js s := by
  obtain ⟨ts,p,c,js,s,lex,parse,ev⟩ := (pass_iff.mp h).evidence
  exact ⟨ts,p,c,js,s,lex,parse,execution_iff.mpr ev.execution,ev⟩

end JsProof.Test262.AsyncReturnedComposition
