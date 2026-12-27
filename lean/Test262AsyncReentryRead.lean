import Test262AsyncReentryState
import Test262AsyncFromSyncAssertions

/-!
The reader consumes every token. All identifiers and binding scopes are
fixed, including the caught reason. Positive numeric literals have the
shared lexer's exact-integer bound. All restricted productions preserve
line breaks, including those inside comments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight textToken numberToken booleanToken assertionEnd
  shapeChecks activeThen same notifyTail rescueTail)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := AsyncFromSync.lexAll

def generator (ts : Tokens) : Option Tokens := do
  take [.word "function",.star,.word "g",.lp,.rp,.lc] (← AsyncFromSync.start "async" ts)

def invoke : List Lexeme := [.word "g",.lp,.rp,.dot]

def simpleRequest : Tokens → Option (Simple × Tokens)
  | ⟨.word "next",_⟩::ts => do pure (.next,← take [.lp,.rp] ts)
  | ⟨.word "return",_⟩::ts => do pure (.ret,← take [.lp,.rp] ts)
  | _ => none

def assertedInstance (ts : Tokens) : Option Tokens := do
  assertionEnd [] (← take [.word "assert",.lp,.word "result",.word "instanceof",
    .word "Promise"] ts)

def thrown (extra : List Lexeme) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ts ← take [.word "new",.word "Test262Error",.lp] (← AsyncFromSync.start "throw" ts)
  let (label,ts) ← textToken ts
  let ts ← take (extra ++ [.rp]) ts
  pure (label,← AsyncFromSync.endFunction ts)

def rejection (ts : Tokens) : Option (Program × Tokens) := do
  let (msg,ts) ← textToken ts
  let ts ← take ([.word "var",.word "result",.eq] ++ invoke ++ [.word "throw",.lp,
    .word "new",.word "Test262Error",.lp,.word "errormessage",.rp,.rp])
    (← AsyncFromSync.finish ts)
  let ts ← assertedInstance (← AsyncFromSync.finish ts)
  let ts ← take [.word "result",.dot,.word "then",.lp,.word "function",.lp,.rp,.lc] ts
  let (_,ts) ← thrown [] ts
  let ts ← take [.comma,.word "function",.lp,.word "e",.rp,.lc,.word "if",.lp,.bang,.lp,
    .word "e",.dot,.word "message",.eq,.word "errormessage",.rp,.rp,.lc] ts
  let (_,ts) ← thrown [.plus,.word "e"] ts
  pure (.message msg,← notifyTail (← take [.rc,.rp] ts))

def empty (ts : Tokens) : Option (Program × Tokens) := do
  let ts ← take [.rc] (← generator ts)
  if let some t := take [.word "var",.word "errormessage",.eq] ts then
    rejection t
  else if let some t := take ([.word "var",.word "result",.eq] ++ invoke) ts then
    let (m,t) ← simpleRequest t
    pure (.one m false,← assertedInstance (← AsyncFromSync.finish t))
  else
    let (m,t) ← simpleRequest (← take invoke ts)
    let t ← shapeChecks (← take activeThen t)
    pure (.one m true,← notifyTail (← take [.rc,.rp] t))

def expectedDatum : Tokens → Option (Values.Datum × Tokens)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | _ => none

def fields (counter : String) (identity : Bool) (ts : Tokens) : Option (Fields × Tokens) := do
  let ts ← take (same ++ [.increment,.word counter,.comma]) ts
  let (order,ts) ← numberToken ts
  let ts ← assertionEnd [] ts
  let (want,ts) ← if identity then do
    let ts ← take (same ++ [.word "caughtErr",.comma,.word "thrownErr"]) ts
    pure (Expected.caught,ts)
  else do
    let ts ← take (same ++ [.word "result",.dot,.word "value",.comma]) ts
    let (v,ts) ← expectedDatum ts
    pure (Expected.datum v,ts)
  let ts ← take (same ++ [.word "result",.dot,.word "done",.comma]) (← assertionEnd [] ts)
  let (done,ts) ← booleanToken ts
  pure (⟨order,want,done⟩,← assertionEnd [] ts)

def yielding (ts : Tokens) : Option (Values.Datum × Tokens) := do
  let (n,ts) ← numberToken (← AsyncFromSync.start "yield" ts)
  pure (.number (.ofNat n),← AsyncFromSync.finish ts)

def observe (counter : String) (identity : Bool) (ts : Tokens) :
    Option (Fields × Fields × Tokens) := do
  let ts ← take [.word "iter",.eq,.word "g",.lp,.rp] ts
  let start := [.word "iter",.dot,.word "next",.lp,.rp] ++ activeThen
  let (first,ts) ← fields counter false (← take start (← AsyncFromSync.finish ts))
  let (last,ts) ← fields counter identity (← take start ts)
  let ts ← notifyTail (← take [.rc,.rp] ts)
  pure (first,last,← rescueTail (← take [.rc,.rp] ts))

def interruptReturn (ts : Tokens) : Option (Program × Tokens) := do
  let ts ← take [.word "var",.word "iter"] ts
  let ts ← take [.word "var",.word "executionorder",.eq,.number 0] (← AsyncFromSync.finish ts)
  let ts ← take [.word "var",.word "valueisset",.eq,.word "false"] (← AsyncFromSync.finish ts)
  let ts ← generator (← AsyncFromSync.finish ts)
  let ts ← take [.word "iter",.dot,.word "return",.lp] ts
  let (v,ts) ← numberToken ts
  let ts ← take ([.rp] ++ activeThen ++ [.word "assert",.lp,.word "valueisset"]) ts
  let (mid,ts) ← fields "executionorder" false (← assertionEnd [] ts)
  let ts ← rescueTail (← take [.rc,.rp] ts)
  let ts ← take [.word "valueisset",.eq,.word "true"] ts
  let (first,ts) ← yielding (← AsyncFromSync.finish ts)
  let (label,ts) ← thrown [] ts
  let (a,b,ts) ← observe "executionorder" false ts
  pure (.nested first (.returning (.number (.ofNat v)) mid) (.trap label) a b,ts)

def interruptThrow (ts : Tokens) : Option (Program × Tokens) := do
  let ts ← take [.word "var",.word "iter",.comma,.word "result"] ts
  let ts ← take [.word "var",.word "thrownErr",.eq,.word "new",.word "Error",.lp]
    (← AsyncFromSync.finish ts)
  let (label,ts) ← textToken ts
  let ts ← take [.word "var",.word "caughtErr"] (← AsyncFromSync.finish (← take [.rp] ts))
  let ts ← take [.word "var",.word "order",.eq,.number 0] (← AsyncFromSync.finish ts)
  let ts ← take [.word "var",.word "promises",.eq,.lb,.rb] (← AsyncFromSync.finish ts)
  let ts ← generator (← AsyncFromSync.finish ts)
  let ts ← take [.word "iter",.dot,.word "throw",.lp,.word "thrownErr",.rp,.dot,
    .word "then",.lp,.word "function",.lp,.rp,.lc,.word "$DONE",.lp,.word "new",
    .word "Test262Error",.lp] ts
  let (_,ts) ← textToken ts
  let ts ← AsyncFromSync.endFunction (← take [.rp,.rp] ts)
  let ts ← take [.comma,.word "function",.lp,.word "e",.rp,.lc,.word "caughtErr",.eq,
    .word "e"] ts
  let ts ← take [.word "order"] (← AsyncFromSync.finish ts)
  let ts ← AsyncFromSync.endFunction (← take [.increment] (← tight ts))
  let (first,ts) ← yielding (← AsyncFromSync.finish (← take [.rp] ts))
  let (second,ts) ← yielding ts
  let (a,b,ts) ← observe "order" true (← take [.rc] ts)
  pure (.nested first (.throwing label) (.another second) a b,ts)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← empty ts <|> interruptReturn ts <|> interruptThrow ts | none
  pure p

end JsProof.Test262.AsyncReentry
