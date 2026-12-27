import Test262ForOfSuspendClient

/-!
Read a generator declaration with a nonempty finite sequence of
literal yields. Only the control generator can delegate. It always
delegates to a fresh call of the original generator, never to the
already suspended outer iterator. Every next call must be followed
by a complete set of observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Suspend
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight textToken)

def yieldPart (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← take [.word "yield"] (← increment "i" ts)
  let (star,ts) ← if let some tail := semi ts then some (false,tail)
    else do
      let tail ← take [.star,.word "values",.lp,.rp,.semi] (← tight ts)
      pure (true,tail)
  pure (star,← increment "j" ts)

def protectedPart (ts : Tokens) : Option ((Place × Bool) × Tokens) := do
  match take [.rc,.word "finally",.lc] ts with
  | some tail =>
    let (star,ts) ← yieldPart tail
    pure ((.cleanup,star),← take [.rc] ts)
  | none =>
    match take [.word "throw"] ts with
    | some after =>
      let ts ← take [.word "new",.word "Error",.lp,.rp,.semi] (← tight after)
      let (unreachable,ts) ← poison ts
      let (star,ts) ← yieldPart (← take ([.rc] ++ catchStart) ts)
      pure ((.handler unreachable,star),← take [.rc] ts)
    | none =>
      let (star,ts) ← yieldPart ts
      pure ((.attempt,star),← take ([.rc] ++ catchStart ++ [.rc]) ts)

def readBody (ts : Tokens) : Option ((Place × Bool) × Tokens) := do
  match take [.word "try",.lc] ts with
  | some tail =>
    let (form,ts) ← protectedPart tail
    let ts ← take [.rc] (← increment "k" ts)
    pure (form,← increment "l" ts)
  | none =>
    let (star,ts) ← yieldPart ts
    let ts ← take [.rc] ts
    pure ((.direct,star),← increment "k" ts)

def readCode (ts : Tokens) : Option (Code × Tokens) := do
  let (generator,ts) ← values ts
  let x :: rest := generator.values | none
  guard generator.poison.isNone
  let ts ← produce "dataIterator" ts
  let ts ← take [.word "var",.word "controlIterator",.eq,.lp,.word "function",
    .star,.lp,.rp,.lc] ts
  let ((place,star),ts) ← readBody (← head "x" "dataIterator" ts)
  let ts ← take [.rc,.rp,.lp,.rp,.semi] ts
  let ts ← initializeVar "i" (.number 0) ts
  let ts ← initializeVar "j" (.number 0) ts
  let ts ← initializeVar "k" (.number 0) ts
  let ts ← if place.guarded then initializeVar "l" (.number 0) ts else some ts
  pure (⟨x,rest,place,star⟩,ts)

def readProbe (name : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts
  let (n,ts) ← smallNumber ts
  let (msg,ts) ← textToken (← take [.comma] ts)
  pure (⟨n,msg⟩,← take [.rp,.semi] ts)

def readRequests (guarded : Bool) : Nat → Tokens → Option (List Request)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ts ← take [.word "controlIterator",.dot,.word "next",.lp,.rp,.semi] ts
    let (i,ts) ← readProbe "i" ts
    let (j,ts) ← readProbe "j" ts
    let (k,ts) ← readProbe "k" ts
    let (l,ts) ← if guarded then do
      let (l,tail) ← readProbe "l" ts
      pure (some l,tail)
    else pure (none,ts)
    pure (⟨i,j,k,l⟩ :: (← readRequests guarded n ts))

def read (ts : Tokens) : Option Client := do
  let (p,ts) ← readCode ts
  let requests ← readRequests p.place.guarded ts.length ts
  guard (!requests.isEmpty)
  pure ⟨p,requests⟩

end JsProof.Test262.ForOf.Suspend
