import Test262EvalSyntaxParse

/-!
Every admitted syntax test includes the whole outer source, a fresh error per invocation, exact count, proof of the inner error and an independent observation by constructor or prototype. No unsupported parser result is treated as a passing test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSyntax
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish tight textToken numberToken)
open EvalResult (Site Engine Performs)
open JumpEval (realm allocateError)
open GeneratorMeta (World poisonCall)

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Observed caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller p).mpr ok⟩

theorem Pass.results {caller src} (ok : Pass caller src) :
    ∃ ts p es t, LexedWith lex caller src ts ∧ parse ts = some p ∧
      run p.start p.tasks = some (es,t) ∧ es.length = p.tasks.length ∧
      0 < es.length ∧ es.Pairwise (fun a b => a.error ≠ b.error) ∧
      ∀ e ∈ es, ∃ task before after, task ∈ p.tasks ∧ Checked caller before task e after := by
  obtain ⟨ts,p,lexed,parsed,es,t,seq,count,someErrors,fresh⟩ := ok
  exact ⟨ts,p,es,t,lexed,parsed,(run_iff caller).mpr seq,count,someErrors,fresh,
    fun _ seen => seq.checked seen⟩

end JsProof.Test262.EvalSyntax
