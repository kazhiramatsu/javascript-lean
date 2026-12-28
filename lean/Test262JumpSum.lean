import Test262JumpSumProgram
import Test262ClassicForLabelRead

/-!
Only explicit unlabelled jump semicolons are accepted. They may come after a line terminator. The update remains restricted across newlines. The complete declaration, test, summation and assertion are mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpSum
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken textToken tight)

def lex := ClassicForLabel.lex

def mode (ts : Tokens) : Option (Mode × Tokens) := do
  if let some rest := take [.word "true",.rp,.word "continue",.semi,.word "else",.lc,.rc] ts then
    pure (.skipAll,rest)
  else
    let (m+1,rest) ← numberToken (← take [.word "i",.same] ts) | none
    pure (.stopAfter m,← take [.rp,.lc,.word "break",.semi,.rc] rest)

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "sum",.eq,.number 0,.semi,
    .word "for",.lp,.word "var",.word "i",.eq,.number 1,.semi,.word "i",.word "<="] ts
  let (limit,ts) ← numberToken ts
  let ts ← take [.semi,.word "i"] ts
  let (kind,ts) ← mode (← take [.increment,.rp,.lc,.word "if",.lp] (← tight ts))
  let (want,ts) ← numberToken (← take [.word "sum",.addEq,.word "i",.semi,.rc,
    .word "assert",.dot,.word "sameValue",.lp,.word "sum",.comma] ts)
  let (message,ts) ← textToken (← take [.comma] ts)
  let [] ← take [.rp,.semi] ts | none
  pure ⟨limit,kind,want,message⟩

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

end JsProof.Test262.JumpSum
