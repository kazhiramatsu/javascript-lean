import Test262AsyncFromHelpersLoop

/-!
Only the pinned asyncTest and assert.throwsAsync forms are accepted.
The async arrow either returns the first request or awaits the first and
then returns a throw request. The latter arm must perform both assertions
on the final, separately awaited request. Every token is consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (take start textToken assertionEnd same Payload Generator)

def delegate (source : Source) (ts : Tokens) : Option (String × Generator × Tokens) := do
  let ts ← take [.word "function",.star] (← start "async" ts)
  let (name,ts) ← word ts
  guard (["asyncg","wrapper","asyncGenerator","iter","asyncIterator"].contains name)
  let ts ← take [.lp,.rp,.lc] ts
  let (returning,ts) ← match start "return" ts with
    | some ts => pure (true,ts)
    | none => pure (false,ts)
  let ts ← useSource source (← take [.star] (← start "yield" ts))
  let ts ← take [.rc] (← ending ts)
  pure (name,{iter := source.iter, returning},ts)

def instanceName (fn : String) (ts : Tokens) : Option (Option String × Tokens) := do
  match word ts with
  | some (decl,rest) =>
    if decl == "var" || decl == "let" then
      let (it,ts) ← word rest
      guard ((it == "iter" || it == "asyncIterator") && it != fn)
      pure (some it,← ending (← take [.eq,.word fn,.lp,.rp] ts))
    else pure (none,ts)
  | _ => none

def plainError (pre : Prelude) (ts : Tokens) : Option (Prelude × Tokens) := do
  match take [.word "var",.word "thrownError",.eq,.lc,.word "name",.colon] ts with
  | none => pure (pre,ts)
  | some ts =>
    guard (pre.saved.isNone && pre.injected.isNone)
    let (_,ts) ← textToken ts
    pure ({pre with injected := some .object},← ending (← take [.rc] ts))

def argument (pre : Prelude) (ts : Tokens) : Option (Option Payload × Tokens) := do
  match take [.rp] ts with
  | some ts => pure (none,ts)
  | none =>
    let (name,ts) ← word ts
    let ts ← take [.rp] ts
    match name with
    | "uncaughtError" =>
      guard (pre.injected = some .error)
      pure (some .injected,ts)
    | "thrownError" =>
      if pre.injected = some .object then pure (some .injected,ts)
      else
        guard (pre.saved = some .catchError)
        pure (some .saved,ts)
    | _ => none

def expected (pre : Prelude) (ts : Tokens) : Option (Constructor × Tokens) := do
  let (name,ts) ← word ts
  match name with
  | "TypeError" => pure (.typeError,ts)
  | "CatchError" =>
    guard (pre.saved = some .catchError)
    pure (.catchError,ts)
  | "Reject" =>
    guard (pre.saved = some .reject)
    pure (.reject,ts)
  | _ => none

def subject (pre : Prelude) (ctor : Constructor) (fn : String) (it : Option String)
    (ts : Tokens) : Option (Scenario × Tokens) := do
  match it with
  | none =>
    let ts ← take [.word fn,.lp,.rp,.dot,.word "next",.lp,.rp] ts
    pure (.direct ctor,ts)
  | some it =>
    let ts ← take [.lc,.word "await",.word it,.dot,.word "next",.lp,.rp] ts
    let ts ← take [.word it,.dot,.word "throw",.lp] (← start "return" (← ending ts))
    let (arg,ts) ← argument pre ts
    pure (.resumed ctor arg,← take [.rc] (← ending ts))

def terminalChecks (it : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "const",.word "result",.eq,.word "await",
    .word it,.dot,.word "next",.lp,.rp] ts
  let ts ← take [.word "assert",.lp,.word "result",.dot,.word "done"] (← ending ts)
  let ts ← take (same ++ [.word "result",.dot,.word "value",.comma,.word "undefined"])
    (← assertionEnd [] ts)
  assertionEnd [] ts

def delegatedClient (pre : Prelude) (source : Source) (ts : Tokens) :
    Option (Program × Tokens) := do
  guard (!pre.caught && !pre.entries)
  let (fn,g,ts) ← delegate source ts
  let (it,ts) ← instanceName fn ts
  let (pre,ts) ← plainError pre ts
  let ts ← beginClient ts
  let ts ← take [.word "await",.word "assert",.dot,.word "throwsAsync",.lp] ts
  let (ctor,ts) ← expected pre ts
  let ts ← arrow (← start "async" (← take [.comma] ts))
  let (scenario,ts) ← subject pre ctor fn it ts
  let (cs,ts) ← comparisons pre (← assertionEnd [] ts)
  let ts ← match it with
    | none => pure ts
    | some it => terminalChecks it ts
  pure (⟨g,source.watch,pre.saved,pre.injected,scenario,cs⟩,← endClient ts)

def parse (ts : Tokens) : Option Program := do
  let (pre,ts) ← readPrelude ts
  let (source,ts) ← producer pre ts
  let (p,[]) ← (match take [.word "async"] ts with
    | some _ => delegatedClient pre source ts
    | none => loopClient pre source ts) | none
  pure p

end JsProof.Test262.AsyncFromHelpers
