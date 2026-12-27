import Test262AsyncFromHelpersProducer

/-!
Loop bodies close immediately on break. The empty loop must stop on
the first result. The catch body observes a string rejection before any
outer assertions. Only fresh lexical bindings outside the producer scope
are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (take tight textToken numberToken start assertionEnd same)

def arrow (ts : Tokens) : Option Tokens := do
  take [.arrow] (← tight (← take [.lp,.rp] ts))

def beginClient (ts : Tokens) : Option Tokens := do
  let ts ← start "async" (← take [.word "asyncTest",.lp] ts)
  match take [.word "function",.lp,.rp,.lc] ts with
  | some ts => pure ts
  | none => take [.lc] (← arrow ts)

def endClient (ts : Tokens) : Option Tokens := do
  ending (← take [.rc,.rp] ts)

def comparison (key : Counter) (name : String) (ts : Tokens) :
    Option (Comparison × Tokens) := do
  let ts ← take (same ++ [.word name,.comma]) ts
  let (n,ts) ← numberToken ts
  pure (⟨key,n⟩,← assertionEnd [] ts)

def comparisons (pre : Prelude) (ts : Tokens) : Option (List Comparison × Tokens) := do
  let (head,ts) ← if pre.entries then do
      let (c,ts) ← comparison .iterations "iterationCount" ts
      pure ([c],ts)
    else pure ([],ts)
  match pre.counter with
  | none => pure (head,ts)
  | some name =>
    match comparison .watch name ts with
    | some (c,ts) => pure (head ++ [c],ts)
    | none =>
      -- The original throw-null script increments throwGets but does
      -- not assert on it. The independent postcondition still does.
      guard (name = "throwGets")
      pure (head,ts)

def iteration (source : Source) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "for",.word "await",.lp] ts
  let (kind,ts) ← word ts
  guard (kind == "let" || kind == "const")
  let (binding,ts) ← word ts
  guard (binding == "_" || binding == "x")
  let ts ← useSource source (← take [.word "of"] ts)
  take [.rp] ts

def readLoop (pre : Prelude) (source : Source) (ts : Tokens) : Option (Loop × Tokens) := do
  if pre.caught then
    guard (!pre.entries)
    let ts ← iteration source (← take [.word "try",.lc] ts)
    let ts ← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,
      .word "caught",.eq,.word "true"] ts
    let ts ← take (same ++ [.word "e",.comma]) (← ending ts)
    let (reason,ts) ← textToken ts
    pure (.trap reason,← take [.rc] (← assertionEnd [] ts))
  else
    let ts ← iteration source ts
    match take [.semi] ts with
    | some ts =>
      guard (!pre.entries)
      pure (.empty,ts)
    | none =>
      let ts ← take [.lc] ts
      let ts ← if pre.entries then one "iterationCount" ts else pure ts
      let ts ← ending (← take [.word "break"] ts)
      pure (.exit pre.entries,← take [.rc] ts)

def loopClient (pre : Prelude) (source : Source) (ts : Tokens) :
    Option (Program × Tokens) := do
  guard pre.counter.isSome
  let (loop,ts) ← readLoop pre source (← beginClient ts)
  let (cs,ts) ← comparisons pre ts
  guard (!cs.isEmpty)
  let ts ← if pre.caught then
      assertionEnd [] (← take [.word "assert",.lp,.word "caught"] ts)
    else pure ts
  let p := Program.mk {iter := source.iter} source.watch pre.saved pre.injected (.loop loop) cs
  pure (p,← endClient ts)

end JsProof.Test262.AsyncFromHelpers
