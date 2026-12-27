import Test262AsyncConstructJobs

/-!
Complete source reader for the dynamic clients. Declaration, invocation,
notification and error handling retain their lexical boundaries. The
constructor's text arguments are passed to compile without normalization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct
open Values (Datum Text)
open AsyncFromSync (take tight numberToken textToken booleanToken endFunction
  same activeThen assertionEnd notifyTail)

def literalHead (ts : Tokens) : Option Tokens := do
  let ts ← AsyncFromSync.start "async" ts
  take [.word "function",.star,.lp,.rp,.lc] ts

def declaration (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "AsyncGeneratorFunction",.eq,.word "Object",.dot,
    .word "getPrototypeOf",.lp] ts
  let ts ← take [.rc,.rp,.dot,.word "constructor"] (← literalHead ts)
  AsyncFromSync.finish ts

def strings : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (s,ts) ← textToken ts
    if let some t := take [.comma] ts then
      let (ss,t) ← strings n t
      pure (s::ss,t)
    else pure ([s],ts)

def createCall (ts : Tokens) : Option (List Text × Tokens) := do
  let ts ← take [.word "AsyncGeneratorFunction",.lp] ts
  if let some t := take [.rp] ts then pure ([],t)
  else
    let (args,ts) ← strings 3 ts
    pure (args,← take [.rp] ts)

def arguments (ts : Tokens) : Option (List Datum × Tokens) := do
  if let some t := take [.rp] ts then pure ([],t)
  else
    let (x,ts) ← numberToken ts
    let (y,ts) ← numberToken (← take [.comma] ts)
    pure ([.number (.ofNat x),.number (.ofNat y)],← take [.rp] ts)

def expect (ts : Tokens) : Option (Expect × Tokens) := do
  let ts ← take ([.word "iter",.dot,.word "next",.lp,.rp] ++ activeThen ++
    same ++ [.word "result",.dot,.word "value",.comma]) ts
  let (v,ts) ← if let some t := take [.word "undefined"] ts then pure (Datum.undef,t)
    else do let (n,t) ← numberToken ts; pure (Datum.number (.ofNat n),t)
  let ts ← take (same ++ [.word "result",.dot,.word "done",.comma]) (← assertionEnd [] ts)
  let (done,ts) ← booleanToken ts
  pure (⟨v,done⟩,← take [.rc,.rp] (← assertionEnd [] ts))

def invoke (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "g",.eq] ts
  let (entry,ts) := match take [.word "new"] ts with
    | some ts => (Entry.construct,ts)
    | none => (Entry.call,ts)
  let (argv,ts) ← createCall ts
  let ts ← take [.word "var",.word "iter",.eq,.word "g",.lp] (← AsyncFromSync.finish ts)
  let (inputs,ts) ← arguments ts
  let ts ← AsyncFromSync.finish ts
  let ts ← match take [.word "var",.word "result"] ts with
    | some t => AsyncFromSync.finish t
    | none => pure ts
  let (e,ts) ← expect ts
  let (first,last,ts) ← if let some t := take [.dot,.word "then",.lp,.word "undefined",
      .comma,.word "$DONE",.rp] ts then do
    let (e2,t) ← expect (← AsyncFromSync.finish t)
    pure (some e,e2,t)
  else pure (none,e,ts)
  let [] ← notifyTail ts | none
  pure (.invoke ⟨entry,argv,inputs,first,last⟩)

def errorBranch (withError : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "new",.word "Test262Error",.lp] (← AsyncFromSync.start "throw" ts)
  let (_,ts) ← textToken ts
  let ts ← if withError then take [.plus,.word "e"] ts else pure ts
  endFunction (← take [.rp] ts)

def early (ts : Tokens) : Option Program := do
  let (accepted,ts) ← createCall ts
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc] (← AsyncFromSync.finish ts)
  let (immediate,ts) ← createCall ts
  let ts ← assertionEnd [] (← endFunction ts)
  let ts ← take [.word "var",.word "withinAsyncGenerator",.eq] ts
  let (rejected,ts) ← createCall (← literalHead ts)
  let ts ← AsyncFromSync.finish (← endFunction ts)
  let ts ← take [.word "withinAsyncGenerator",.lp,.rp,.dot,.word "next",.lp,.rp,.dot,
    .word "then",.lp,.word "function",.lp,.rp,.lc] ts
  let ts ← take [.comma,.word "function",.lp,.word "e",.rp,.lc,.word "if",.lp,.bang,.lp,
    .word "e",.word "instanceof",.word "SyntaxError",.rp,.rp,.lc] (← errorBranch false ts)
  let [] ← notifyTail (← take [.rc,.rp] (← errorBranch true ts)) | none
  pure (.early ⟨accepted,immediate,rejected⟩)

def parse (ts : Tokens) : Option Program := do
  let ts ← declaration ts
  invoke ts <|> early ts

end JsProof.Test262.AsyncConstruct
