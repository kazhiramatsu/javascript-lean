import Test262LexicalUpdateCheck
import Test262ClassicForLabelRead

/-!
Only complete assert.throws(TypeError, function(){ ... }) Scripts. Line breaks before a postfix ++ are forbidden even inside comments. Both header semicolons are explicit. An update in the body can terminate at a closing brace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalUpdate
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight)
open ForOf (smallNumber)

def lex := ClassicForLabel.lex

def classicHead (ts : Tokens) : Option (Program × Tokens) := do
  let (initial,ts) ← smallNumber (← take [.eq] ts)
  let (limit,ts) ← smallNumber (← take [.semi,.word "i",.word "<"] ts)
  let ts ← tight (← take [.semi,.word "i"] ts)
  pure (.classic initial limit,← take [.increment,.rp,.lc,.rc] ts)

def arrayHead (ts : Tokens) : Option (Program × Tokens) := do
  let (iterate,ts) ← match take [.word "in"] ts with
    | some more => pure (false,more)
    | none => do pure (true,← take [.word "of"] ts)
  let (a,ts) ← smallNumber (← take [.lb] ts)
  let (b,ts) ← smallNumber (← take [.comma] ts)
  let (c,ts) ← smallNumber (← take [.comma] ts)
  let ts ← tight (← take [.rb,.rp,.lc,.word "x"] ts)
  let ts ← AsyncFromSync.finish (← take [.increment] ts)
  pure (.enumeration iterate a b c,← take [.rc] ts)

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "for",.lp,.word "const"] ts
  let (p,ts) ← match take [.word "i"] ts with
    | some more => classicHead more
    | none => do arrayHead (← take [.word "x"] ts)
  let [] ← take [.rc,.rp,.semi] ts | none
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

end JsProof.Test262.LexicalUpdate
