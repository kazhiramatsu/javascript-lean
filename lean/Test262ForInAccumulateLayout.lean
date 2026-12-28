import Test262ForInAccumulateProgram
import Test262ForInEvalInner

/-!
Require the complete object literal, call and optional declaration
placement. All data values, searched substrings and negative conditions
are obtained from the source. No arbitrary member names are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)
open GeneratorMeta (ascii)
open ForInEval (digitValue allQueries comparisonTokens index)
open ForInGuard (testError)

def cell (name : String) (ts : Tokens) := do
  digitValue (← take [.word name,.colon] ts)

def row (name : String) (ts : Tokens) : Option (Row × Tokens) := do
  let ts ← take [.word name,.colon,.lc] ts
  let (a,ts) ← cell (name ++ "a") ts
  let (b,ts) ← cell (name ++ "b") (← take [.comma] ts)
  let (c,ts) ← cell (name ++ "c") (← take [.comma] ts)
  let (d,ts) ← cell (name ++ "d") (← take [.comma] ts)
  pure (⟨a,b,c,d⟩,← take [.rc] ts)

def readMatrix (ts : Tokens) : Option (Matrix × Tokens) := do
  let ts ← take [.word "__hash__map",.eq,.lc] ts
  let (a,ts) ← row "a" ts
  let (b,ts) ← row "b" (← take [.comma] ts)
  let (c,ts) ← row "c" (← take [.comma] ts)
  let (d,ts) ← row "d" (← take [.comma] ts)
  pure (⟨a,b,c,d⟩,← take [.rc,.semi] ts)

def beginLoop (head : Bool) (name : String) :=
  take ([.word "for",.lp] ++ (if head then [.word "var"] else []) ++ [.word name,.word "in"])

def grid (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__hash__map",.comma,.word "__arr"] ts
  let vars := take [.comma,.word "__key",.comma,.word "__ind"] ts
  let (rows,ts) ← readMatrix (← take [.semi] (vars.getD ts))
  let ts ← take [.word "__arr",.eq,.str [],.semi] ts
  let ts ← take [.word "__hash__map",.rp,.lc] (← beginLoop vars.isNone "__key" ts)
  let ts ← take [.word "__hash__map",.lb,.word "__key",.rb,.rp,.lc,.word "__arr",.addEq,
    .lp,.str [],.plus,.word "__ind",.plus,.word "__hash__map",.lb,.word "__key",.rb,
    .lb,.word "__ind",.rb,.rp,.semi,.rc,.rc] (← beginLoop vars.isNone "__ind" ts)
  let (qs,[]) ← allQueries "__arr" .bitAnd 16 false ts | none
  pure ⟨.grid vars.isNone rows,.contains .bitAnd qs none⟩

def forbidden (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (q,ts) ← comparisonTokens "__accum" (← take [.word "if",.lp] ts)
  let ts ← take [.rp,.lc] ts
  let ts ← testError ([.plus] ++ index "__accum" ++ [.str q,.rp]) ts
  pure (q,← take [.rc] ts)

def ctor (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__accum"] ts
  let vars := take [.comma,.word "key"] ts
  let ts ← take [.semi,.word "function",.word "FACTORY",.lp,.rp,.lc,
    .word "this",.dot,.word "prop",.eq] (vars.getD ts)
  let (a,ts) ← digitValue ts
  let (b,ts) ← textToken (← take [.semi,.word "this",.dot,.word "hint",.eq] ts)
  let ts ← take [.rc,.semi,.word "FACTORY",.dot,.word "prototype",.eq,.lc,
    .word "feat",.colon] ts
  let (c,ts) ← digitValue ts
  let (d,ts) ← textToken (← take [.comma,.word "hint",.colon] ts)
  let ts ← take [.rc,.semi,.word "var",.word "__instance",.eq,.word "new",.word "FACTORY",
    .semi,.word "__accum",.eq,.str [],.semi] ts
  let ts ← take [.word "__instance",.rp,.lc,.word "__accum",.addEq,.lp,.word "key",.plus,
    .word "__instance",.lb,.word "key",.rb,.rp,.semi,.rc] (← beginLoop vars.isNone "key" ts)
  let (qs,ts) ← allQueries "__accum" .short 3 true ts
  let (bad,[]) ← forbidden ts | none
  pure ⟨.constructed vars.isNone ⟨a,b,c,d⟩,.contains .short qs (some bad)⟩

end JsProof.Test262.ForInAccumulate
