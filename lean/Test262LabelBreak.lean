import Test262LabelBreakCheck
import Test262ForInGuardLex

/-!
Consume both own properties, the complete body, the target on the same line as break, and the final failure guard. The expected integer is parsed from the actual comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelBreak
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight numberToken)

def lex := AsyncFromSync.lexAll

def parse (ts : Tokens) : Option Program := do
  let (a,ts) ← numberToken (← take [.word "var",.word "object",.eq,.lc,.word "p1",.colon] ts)
  let (b,ts) ← numberToken (← take [.comma,.word "p2",.colon] ts)
  let (init,ts) ← numberToken (← take [.rc,.semi,.word "var",.word "result",.eq] ts)
  let ts ← take [.semi,.word "lbl",.colon,.word "for",.lp,.word "var",.word "i",
    .word "in",.word "object",.rp,.lc,.word "result",.addEq,.word "object",.lb,
    .word "i",.rb,.semi,.word "break"] ts
  let ts ← take [.word "lbl",.semi,.rc,.word "if",.lp,.bang,.lp,.word "result",.same]
    (← tight ts)
  let (want,ts) ← numberToken ts
  let ts ← ForInGuard.testError [] (← take [.rp,.rp,.lc] ts)
  let [] ← take [.rc] ts | none
  pure ⟨a,b,init,want⟩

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

end JsProof.Test262.LabelBreak
