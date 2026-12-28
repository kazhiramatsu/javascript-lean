import Test262JumpEvalCheck
import Test262ForInGuardLex

/-!
Preserve the eval argument from the Script source, including its exact code units. Both protected sentinel failures and the instanceof check are mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpEval
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight textToken)
open ForInGuard (testError)

def lex := AsyncFromSync.lexAll

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "x",.eq,.number 0,.comma,.word "y",.eq,.number 0,.semi,
    .word "try",.lc,.word "LABEL1",.colon,.word "do",.lc,.word "x"] ts
  let (p,ts) ← textToken (← take [.increment,.semi,.word "eval",.lp] (← tight ts))
  let ts ← take [.rp,.semi,.word "y"] ts
  let ts ← take [.increment,.semi,.rc,.word "while",.lp,.number 0,.rp,.semi] (← tight ts)
  let ts ← testError [] ts
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.bang,.lp,
    .word "e",.word "instanceof",.word "SyntaxError",.rp,.rp,.lc] ts
  let [] ← take [.rc,.rc] (← testError [] ts) | none
  pure p

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

end JsProof.Test262.JumpEval
