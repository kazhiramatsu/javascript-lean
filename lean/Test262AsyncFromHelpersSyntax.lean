import Test262AsyncFromHelpersCheck

/-!
Complete producer declarations and the sole admitted constructor
poisoning pattern. Only the fixed global bindings and method-local
p may occur. A local p is always initialized and immediately consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (take tight textToken numberToken booleanToken
  endObject endFunction start throwSaved Payload Wrapper Method Iterator Record)

abbrev Tokens := AsyncFromSync.Tokens
abbrev ending := AsyncFromSync.finish
abbrev lexAll := AsyncFromSync.lexAll

def units (name : String) : Values.Text := (bytes name).map Char.toNat

def word : Tokens → Option (String × Tokens)
  | ⟨.word name,_⟩ :: ts => some (name,ts)
  | _ => none

structure Prelude where
  counter : Option String
  entries : Bool
  caught : Bool
  saved : Option Constructor
  injected : Option Constructor
  deriving Repr

def zero (name : String) (ts : Tokens) := do
  ending (← take [.word "var",.word name,.eq,.number 0] ts)

def one (name : String) (ts : Tokens) := do
  ending (← take [.word name,.addEq,.number 1] ts)

def readCounter (ts : Tokens) : Option (Option String × Tokens) := do
  match ts with
  | ⟨.word "var",_⟩ :: ⟨.word k,_⟩ :: rest =>
    match k with
    | "returnCount" | "finallyCount" | "throwGets" | "returnGets" =>
      pure (some k,← zero k ts)
    | "returnArgumentsLength" | "nextArgumentsLength" => pure (some k,← ending rest)
    | _ => pure (none,ts)
  | _ => pure (none,ts)

def readConstructor (ts : Tokens) : Option (Option Constructor × Tokens) := do
  match take [.word "function",.word "CatchError",.lp,.rp,.lc,.rc] ts with
  | some ts =>
    let ts ← take [.word "var",.word "thrownError",.eq,.word "new",
      .word "CatchError",.lp,.rp] ts
    pure (some .catchError,← ending ts)
  | none =>
    match take [.word "function",.word "Reject",.lp,.rp,.lc,.rc] ts with
    | some ts => pure (some .reject,ts)
    | none => pure (none,ts)

def readPrelude (ts : Tokens) : Option (Prelude × Tokens) := do
  let (entries,ts) ← match zero "iterationCount" ts with
    | some ts => pure (true,ts)
    | none => pure (false,ts)
  let (counter,ts) ← readCounter ts
  let (caught,ts) ← match take [.word "var",.word "caught",.eq,.word "false"] ts with
    | some ts => pure (true,← ending ts)
    | none => pure (false,ts)
  let (saved,ts) ← readConstructor ts
  let (injected,ts) ← match take [.word "var",.word "uncaughtError",.eq,.word "new",
      .word "Error",.lp] ts with
    | some ts => do
      let (_,ts) ← textToken ts
      pure (some Constructor.error,← ending (← take [.rp] ts))
    | none => pure (none,ts)
  pure (⟨counter,entries,caught,saved,injected⟩,ts)

def readRejection (pre : Prelude) (ts : Tokens) : Option (Wrapper × Tokens) := do
  let ts ← take [.word "Promise",.dot,.word "reject",.lp] ts
  let (v,ts) ← match textToken ts with
    | some (value,ts) => pure (Payload.text value,ts)
    | none => do
      guard (pre.saved = some .reject)
      pure (Payload.saved,← take [.word "new",.word "Reject",.lp,.rp] ts)
  pure (.rejected v,← take [.rp] ts)

/-- The original promise is fulfilled with an inert primitive. Only
    the subsequent constructor lookup is abrupt. -/
def poison (pre : Prelude) (ts : Tokens) : Option Tokens := do
  guard (pre.saved = some .catchError)
  let ts ← take [.word "const",.word "p",.eq,.word "Promise",.dot,.word "resolve",.lp] ts
  let (_,ts) ← textToken ts
  let ts ← ending (← take [.rp] ts)
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "p",
    .comma,.str (units "constructor"),.comma,.lc,.word "get",.lp,.rp,.lc] ts
  let ts ← endFunction (← throwSaved true ts)
  ending (← take [.rp] (← endObject ts))

def readValue (pre : Prelude) (poisoned : Bool) (ts : Tokens) :
    Option (Wrapper × Tokens) := do
  if poisoned then
    pure (.poisoned .saved,← take [.word "p"] ts)
  else
    match numberToken ts with
    | some (n,ts) => pure (.plain (.num n),ts)
    | none =>
      match take [.word "undefined"] ts with
      | some ts => pure (.plain .undef,ts)
      | none => readRejection pre ts

def normalRecord (pre : Prelude) (poisoned : Bool) (ts : Tokens) :
    Option (Record × Tokens) := do
  let ts ← take [.lc] ts
  let (v,ts) ← match take [.word "value",.colon] ts with
    | some ts => do
      let (v,ts) ← readValue pre poisoned ts
      pure (v,← take [.comma] ts)
    | none => do
      guard (!poisoned)
      pure (Wrapper.plain .undef,ts)
  let (d,ts) ← booleanToken (← take [.word "done",.colon] ts)
  pure (.values d v,← endObject ts)

def recordBody (pre : Prelude) (ts : Tokens) : Option (Method × Tokens) := do
  let (poisoned,ts) ← match poison pre ts with
    | some ts => pure (true,ts)
    | none => pure (false,ts)
  let (rec,ts) ← normalRecord pre poisoned (← start "return" ts)
  pure (.object rec,← endFunction ts)

def arity (name : String) (ts : Tokens) := do
  ending (← take [.word name,.eq,.word "arguments",.dot,.word "length"] ts)

structure Source where
  name : String
  invoke : Bool
  iter : Iterator
  watch : Watch
  deriving Repr

end JsProof.Test262.AsyncFromHelpers
