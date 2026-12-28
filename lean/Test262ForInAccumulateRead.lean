import Test262ForInAccumulateLayout

/-!
The helper is declared after the checks but instantiated before
the loop. It must perform exactly the conditional property deletion on
the same object supplied by the outer body.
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

def nullHolder := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp,.semi,
  .word "__obj",.dot,.word "aa",.eq,.number 1,.semi,
  .word "__obj",.dot,.word "ba",.eq,.number 2,.semi,
  .word "__obj",.dot,.word "ca",.eq,.number 3,.semi]

def literalHolder := take [.lc,.word "aa",.colon,.number 1,.comma,.word "ba",.colon,
  .number 2,.comma,.word "ca",.colon,.number 3,.rc,.semi]

def helper := take [.word "function",.word "erasator_T_1000",.lp,.word "hash_map",.comma,
  .word "charactr",.rp,.lc,.word "for",.lp,.word "var",.word "key",.word "in",.word "hash_map",
  .rp,.lc,.word "if",.lp,.word "key",.dot,.word "indexOf",.lp,.word "charactr",.rp,.same,
  .number 0,.rp,.lc,.word "delete",.word "hash_map",.lb,.word "key",.rb,.semi,.rc,.semi,.rc,.rc]

def erasedCheck (plain : Bool) (ts : Tokens) : Option (Guard × Tokens) := do
  if plain then
    let (qs,ts) ← allQueries "__accum" .short 2 true ts
    let (bad,ts) ← forbidden ts
    pure (.contains .short qs (some bad),ts)
  else
    let (a,ts) ← textToken (← take [.word "assert",.lp,.word "__accum",.same] ts)
    let (b,ts) ← textToken (← take [.word "||",.word "__accum",.same] ts)
    let ts ← take [.comma,.str (ascii "Unexpected value: '"),.plus,.word "__accum",
      .plus,.str (ascii "'"),.rp,.semi] ts
    pure (.either a b,ts)

def eraseCase (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__obj",.comma,.word "__accum"] ts
  let extra := take [.comma,.word "__key"] ts
  let ts ← take [.semi,.word "__obj",.eq] (extra.getD ts)
  let ts ← if extra.isSome then literalHolder ts else nullHolder ts
  let ts ← take [.word "__accum",.eq,.str [],.semi] ts
  let ts ← beginLoop extra.isNone "__key" ts
  let ts ← take [.word "__obj",.rp,.lc,.word "erasator_T_1000",.lp,.word "__obj",.comma,
    .str letter,.rp,.semi,.word "__accum",.addEq,.lp,.word "__key",.plus,.word "__obj",.lb,
    .word "__key",.rb,.rp,.semi,.rc] ts
  let (checks,ts) ← erasedCheck extra.isSome ts
  let [] ← helper ts | none
  pure ⟨.erasing extra.isSome,checks⟩

def parse (ts : Tokens) := grid ts <|> ctor ts <|> eraseCase ts

end JsProof.Test262.ForInAccumulate
