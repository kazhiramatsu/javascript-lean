import Test262AsyncYieldMethodObserve
import Test262AsyncFromSyncSyntax

/-!
Read the complete token-generating and Promise-valued delegate sources. The client must request the same abrupt method as the declared iterator. Each ordinary function resets its own syntactic context.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def endCall : List Lexeme := [.rp,.semi]
def thenCall : List Lexeme := [.dot,.word "then",.lp]
def doneCall : List Lexeme := thenCall ++ [.word "$DONE",.comma,.word "$DONE",.rp]
def arrow (ts : Tokens) : Option Tokens := do take [.arrow] (← tight ts)

def generator (name : String) (ts : Tokens) : Option Tokens := do
  take [.word "function",.star,.word name,.lp,.rp,.lc] (← AsyncFromSync.start "async" ts)

def delegate (name : String) (ts : Tokens) : Option Tokens := do
  take [.star,.word name,.semi] (← AsyncFromSync.start "yield" ts)

def directStart (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "asyncIter",.eq,.lc,.lb,.word "Symbol",.dot,
    .word "asyncIterator",.rb,.lp,.rp,.lc] ts
  let ts ← take [.word "this",.semi,.rc,.comma,.word "next",.lp,.rp,.lc]
    (← AsyncFromSync.start "return" ts)
  take [.lc,.word "done",.colon,.word "false",.comma] (← AsyncFromSync.start "return" ts)

def throwingValue (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "get",.word "value",.lp,.rp,.lc] ts
  take [.word "token",.semi,.rc,.rc,.semi,.rc] (← AsyncFromSync.start "throw" ts)

def abrupt (ts : Tokens) : Option (Method × Tokens) := do
  match ts with
  | ⟨.word "return",_⟩ :: ts => pure (.leave,ts)
  | ⟨.word "throw",_⟩ :: ts => pure (.raise,ts)
  | _ => none

def sourceObject (ts : Tokens) : Option (Method × Tokens) := do
  let ts ← take [.word "var",.word "token",.eq,.lc,.rc,.semi] ts
  let ts ← directStart ts
  match take [.word "value",.colon,.word "undefined",.comma,.rc,.semi,.rc,.comma] ts with
  | none => pure (.next,← throwingValue ts)
  | some ts =>
    let (op,ts) ← abrupt ts
    let ts ← AsyncFromSync.start "return" (← take [.lp,.rp,.lc] ts)
    let ts ← take [.lc,.word "done",.colon,.word "false",.comma] ts
    pure (op,← throwingValue ts)

def tokenObserver (ts : Tokens) : Option Tokens := do
  let ts ← arrow (← take (thenCall ++ [.lp,.lc,.word "value",.rc,.rp]) ts)
  take ([.lc] ++ same ++ [.word "value",.comma,.word "token",.rp,.semi,.rc,.rp] ++
    doneCall ++ [.semi]) ts

def tokenTail (op : Method) (ts : Tokens) : Option Tokens := do
  match op with
  | .next => tokenObserver ts
  | .leave | .raise =>
    let ts ← arrow (← take (thenCall ++ [.lp,.rp]) ts)
    let ts ← take [.lc,.word "iter",.dot] ts
    let (actual,ts) ← abrupt ts
    guard (decide (actual = op))
    let ts ← tokenObserver (← take [.lp,.rp] ts)
    take [.rc,.rp,.dot,.word "catch",.lp,.word "$DONE",.rp,.semi] ts

def tokenClient (ts : Tokens) : Option Program := do
  let (op,ts) ← sourceObject ts
  let ts ← generator "f" (← take [.rc,.semi] ts)
  let ts ← delegate "asyncIter" (← take [.word "var",.word "thrown",.semi,.word "try",.lc] ts)
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "thrown",.eq,.word "e",
    .semi,.rc] ts
  let ts ← take [.word "thrown",.semi,.rc,.word "var",.word "iter",.eq,.word "f",
    .lp,.rp,.semi,.word "iter",.dot,.word "next",.lp,.rp] (← AsyncFromSync.start "return" ts)
  let [] ← tokenTail op ts | none
  return ⟨.caught op,[token]⟩

def poisonedMethod (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "get",.word name,.lp,.rp,.lc] ts
  take [.word "new",.word "Test262Error",.lp,
    .str (ascii ("." ++ name ++ " should not be accessed")),.rp,.semi,.rc,.comma]
    (← AsyncFromSync.start "throw" ts)

def rawClient (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "innerPromise",.eq,.word "Promise",.dot,.word "resolve",
    .lp,.str (ascii "unwrapped value"),.rp,.semi] ts
  let ts ← take [.word "value",.colon,.word "innerPromise",.comma,.rc,.semi,.rc,.comma]
    (← directStart ts)
  let ts ← poisonedMethod "throw" (← poisonedMethod "return" ts)
  let ts ← generator "f" (← take [.rc,.semi] ts)
  let ts ← delegate "asyncIter" ts
  let ts ← arrow (← take ([.rc,.word "f",.lp,.rp,.dot,.word "next",.lp,.rp] ++
    thenCall ++ [.word "v"]) ts)
  let [] ← take ([.lc] ++ same ++ [.word "v",.dot,.word "value",.comma,.word "innerPromise",
    .comma,.str (ascii "yield* should not unwrap promises from manually-implemented async iterators"),
    .rp,.semi,.rc,.rp] ++ doneCall) ts | none
  return ⟨.rawPromise,[innerPromise]⟩

end JsProof.Test262.AsyncYieldMethod
