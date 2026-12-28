import Test262JumpCatchCheck
import Test262ForInGuardLex

/-!
A closed function expression, actual call, protected body and post-call assertion. The jump target must name the enclosing loop and occur on the same line as the keyword.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpCatch
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken tight start)
open ForInGuard (ne testError)

def lex := ForInGuard.lex

def jump (ts : Tokens) : Option (Bool × Bool × Tokens) := do
  let (again,ts) ← if let some tail := take [.word "continue"] ts then pure (true,tail)
    else do pure (false,← take [.word "break"] ts)
  if let some tail := take [.semi] ts then pure (again,false,tail)
  else pure (again,true,← take [.word "FOR",.semi] (← tight ts))

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "x",.eq,.number 0,.comma,.word "y",.eq,.number 0,.semi,
    .lp,.word "function",.lp,.rp,.lc,.word "FOR",.colon,.word "for",.lp,.semi,.semi,.rp,.lc,
    .word "try",.lc,.word "x"] ts
  let (limit,ts) ← numberToken (← take [.increment,.semi,.word "if",.lp,.word "x",.same]
    (← tight ts))
  let ts ← take [.rp,.word "return",.semi] ts
  let (thrown,ts) ← numberToken (← start "throw" ts)
  let (again,named,ts) ← jump (← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] ts)
  let (want,ts) ← numberToken (← take [.rc,.rc,.rc,.rp,.lp,.rp,.semi,
    .word "if",.lp,.word "x",ne] ts)
  let ts ← testError [] (← take [.rp,.lc] ts)
  let [] ← take [.rc] ts | none
  pure ⟨again,named,limit,thrown,want⟩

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

end JsProof.Test262.JumpCatch
