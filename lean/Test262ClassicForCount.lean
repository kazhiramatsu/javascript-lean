import Test262ClassicForCountProof
import Test262ClassicForLabelRead
import Test262ForOfScopeTerms

/-!
For an external z increasing from the initial value to its test limit, recover the number of additions. The other form requires the separate bracketed let pattern followed by a one-element literal. Consume every assertion and every token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCount
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight numberToken)
open ForOf (smallNumber)
open ForOf.Lexical (declaration sameValue)
open GeneratorMeta (ascii unpack)

def lex := ClassicForLabel.lex

def count (ts : Tokens) : Option Program := do
  let (z,ts) ← smallNumber (← take [.word "let",.word "z",.eq] ts)
  let (fixed,ts) ← declaration (← take [.semi,.word "let",.word "s",.eq,.number 0,
    .semi,.word "for",.lp] ts)
  let (x,ts) ← smallNumber (← take [.word "x",.eq] ts)
  let (limit,ts) ← smallNumber (← take [.semi,.word "z",.word "<"] ts)
  guard (z ≤ limit)
  let ts ← tight (← take [.semi,.word "z"] ts)
  let ts ← take [.increment,.rp,.lc,.word "s",.addEq,.word "x",.plus,.word "z",.semi,.rc] ts
  let (expected,ts) ← numberToken (← take (Completions.same ++ [.word "s",.comma]) ts)
  guard (expected ≤ 2000000)
  let [] ← take [.comma,.str (ascii "The value of `s` is `2`"),.rp,.semi] ts | none
  pure (.count fixed x z (limit-z) expected)

theorem bound_recovered {z limit : Nat} (ok : z ≤ limit) : z + (limit-z) = limit :=
  Nat.add_sub_of_le ok

def destructured (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "value",.semi,.word "for",.lp,.word "let",.lb,
    .word "x",.rb,.eq,.lb] ts
  let (v,ts) ← smallNumber ts
  let ts ← take [.rb,.semi,.semi,.rp,.lc,.word "value",.eq,.word "x",.semi,
    .word "break",.semi,.rc] ts
  let (t,ts) ← sameValue [.word "typeof",.word "x"] (some "binding is block-scoped") ts
  let (y,[]) ← sameValue [.word "value"] none ts | none
  pure (.pattern v [t,y])

def parse (ts : Tokens) : Option Program := count ts <|> destructured ts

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

end JsProof.Test262.ClassicForCount
