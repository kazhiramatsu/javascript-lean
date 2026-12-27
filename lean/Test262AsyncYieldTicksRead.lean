import Test262AsyncYieldTicksGetter
import Test262AsyncFromSyncSyntax

/-!
Token grammar for a push chain, a dense array of expected strings and the generators under observation. Restricted productions retain line-terminator information. The arrays allow a single trailing comma, with no holes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight start)

abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

def array : Nat → Tokens → Option (List Values.Text × Tokens)
  | _, ⟨.rb,_⟩ :: ts => some ([],ts)
  | n+1, ⟨.str s,_⟩ :: ⟨.comma,_⟩ :: ts => do
    let (vs,ts) ← array n ts
    return (s :: vs,ts)
  | _+1, ⟨.str s,_⟩ :: ⟨.rb,_⟩ :: ts => some ([s],ts)
  | _, _ => none

def arrays (ts : Tokens) : Option (List Values.Text × Tokens) := do
  let ts ← take [.word "var",.word "expected",.eq,.lb] ts
  let (values,ts) ← array (ts.length+1) ts
  let ts ← take [.semi,.word "var",.word "actual",.eq,.lb,.rb,.semi] ts
  return (values,ts)

def pushTokens (t : Tag) : List Lexeme :=
  [.word "actual",.dot,.word "push",.lp,.str t.text,.rp]

def beginGenerator (name : String) (ts : Tokens) : Option Tokens := do
  take [.word "function",.star,.word name,.lp,.rp,.lc] (← start "async" ts)

def timerStep (label : Tag) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.dot,.word "then",.lp,.lp,.rp] ts)
  take ([.arrow] ++ pushTokens label ++ [.rp]) ts

def timerChain (form : Form) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "Promise",.dot,.word "resolve",.lp,.number 0,.rp] ts
  let ts ← timerStep .tick2 (← timerStep .tick1 ts)
  let ts ← if form = .delegated then timerStep .tick3 ts else pure ts
  let ts ← tight (← take [.dot,.word "then",.lp,.lp,.rp] ts)
  let text := if form = .endings then "Ticks for implicit and explicit return undefined"
    else "Ticks for return with thenable getter"
  take [.arrow,.lc,.word "assert",.dot,.word "compareArray",.lp,.word "actual",
    .comma,.word "expected",.comma,.str (GeneratorMeta.ascii text),.rp,.semi,
    .rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts

def request (fn : String) (label : Tag) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word fn,.lp,.rp,.dot,.word "next",.lp,.rp,
    .dot,.word "then",.lp,.word "v"] ts)
  take ([.arrow] ++ pushTokens label ++ [.rp,.semi]) ts

def endings (ts : Tokens) : Option Program := do
  let ts ← take [.rc] (← beginGenerator "g1" ts)
  let ts ← take [.word "return",.semi,.rc] (← beginGenerator "g2" ts)
  let ts ← take [.word "undefined",.semi,.rc] (← start "return" (← beginGenerator "g3" ts))
  let ts ← take [.word "void",.number 0,.semi,.rc] (← start "return" (← beginGenerator "g4" ts))
  let (e,ts) ← arrays ts
  let ts ← timerChain .endings ts
  let ts ← request "g2" .g2 (← request "g1" .g1 ts)
  let [] ← request "g4" .g4 (← request "g3" .g3 ts) | none
  return ⟨.endings,e⟩

def iterator (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "asyncIter",.eq,.lc,.lb,.word "Symbol",.dot,
    .word "asyncIterator",.rb,.lp,.rp,.lc] ts
  let ts ← take [.word "this",.semi,.rc,.comma,.word "next",.lp,.rp,.lc]
    (← start "return" ts)
  take ([.lc,.word "done",.colon,.word "false",.comma,.rc,.semi,.rc,.comma,
    .word "get",.word "return",.lp,.rp,.lc] ++ pushTokens .getReturn ++
    [.semi,.rc,.rc,.semi]) (← start "return" ts)

def interrupted (ts : Tokens) : Option Program := do
  let (e,ts) ← arrays ts
  let delegated := iterator ts
  let form : Form := if delegated.isSome then .delegated else .plain
  let ts ← take (pushTokens .start ++ [.semi]) (← beginGenerator "f" (delegated.getD ts))
  let ts ← start "yield" ts
  let ts ← if delegated.isSome then take [.star,.word "asyncIter"] ts else take [.number 123] ts
  let ts ← take ([.semi] ++ pushTokens .stop ++ [.semi,.rc]) ts
  let ts ← timerChain form ts
  let [] ← take ([.word "var",.word "it",.eq,.word "f",.lp,.rp,.semi,
    .word "it",.dot,.word "next",.lp,.rp,.semi,
    .word "it",.dot,.word "return",.lp,.lc,.word "get",.word "then",.lp,.rp,.lc] ++
    pushTokens .getThen ++ [.semi,.rc,.rc,.rp,.semi]) ts | none
  return ⟨form,e⟩

def parse (ts : Tokens) := endings ts <|> interrupted ts

end JsProof.Test262.AsyncYieldTicks
