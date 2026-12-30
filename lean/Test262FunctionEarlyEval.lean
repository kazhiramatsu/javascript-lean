import Test262FunctionEarlyEvalRun

/-! Classification of one complete outer Script with its direct eval texts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check strict p = true) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,verified ok⟩

theorem Pass.every (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.requests ≠ [] ∧
      ∀ s ∈ p.requests, SyntaxError strict s := by
  obtain ⟨ts,p,scan,parsed,run⟩ := ok
  exact ⟨ts,p,scan,parsed,run.someCall,run.chain.each⟩

end JsProof.Test262.FunctionEarlyEval
