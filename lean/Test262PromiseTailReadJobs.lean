import Test262PromiseTailRead

/-!
Both then calls must use the same promise, each counter has a distinct top-level binding, and every return in a failing branch is mandatory. Restricted productions retain the lexer's line breaks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail.Read
open PromiseMethod (take sameLine variableId)

structure Names where
  source : String
  yes : String
  no : String

def declaration (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← variableId (← take [.word "var"] ts)
  return (name,← take [.eq] t)

def executor (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "new",.word "Promise",.lp,.word "function",.lp] ts
  let (yes,t) ← variableId t
  let (chosen,r,t) ← if let some tail := take [.comma] t then do
    let (no,tail) ← variableId tail
    guard (yes != no)
    pure (no,true,tail)
    else pure (yes,false,t)
  let t ← take [.rp,.lc,.word chosen,.lp,.rp,.semi,.rc,.rp,.semi] t
  return (r,t)

def zero (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← declaration ts
  return (name,← take [.number 0,.semi] t)

def names (ts : Tokens) : Option ((Names × Bool) × Tokens) := do
  let (p,t) ← declaration ts
  let (seed,t) ← executor t
  let (yes,t) ← zero t
  let (no,t) ← zero t
  guard (p != yes && p != no && yes != no)
  return ((⟨p,yes,no⟩,seed),t)

def counter (vars : Names) (ts : Tokens) : Option (Bool × Tokens) := do
  let (name,t) ← variableId ts
  guard (name == vars.yes || name == vars.no)
  return (name == vars.no,t)

def enter : Tokens → Option Tokens := take [.word "function",.lp,.rp,.lc]

def increment (vars : Names) (ts : Tokens) : Option (Increment × Tokens) := do
  let (target,t) ← counter vars (← enter ts)
  let t ← take [.addEq,.number 1,.semi] t
  if let some t := take [.word "throw"] t then
    guard (sameLine t)
    let t ← take [.word "new",.word "Error",.lp,.rp,.semi,.rc] t
    return (⟨target,true⟩,t)
  return (⟨target,false⟩,← take [.rc] t)

def complaint (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ⟨.str msg,_⟩ :: t ← take [.word "$DONE",.lp] ts | none
  guard (!msg.isEmpty)
  return (msg,← take [.rp,.semi] t)

def condition (vars : Names) (ts : Tokens) : Option (Guarded × Tokens) := do
  let (target,t) ← counter vars (← take [.word "if",.lp] ts)
  let ⟨.number n,_⟩ :: t ← take [.word "!=="] t | none
  let (failure,t) ← complaint (← take [.rp,.lc] t)
  let t ← take [.word "return",.semi,.rc] t
  return (⟨target,n,failure⟩,t)

def conditions (vars : Names) : Nat → Reader (List Guarded)
  | 0,_ => none
  | n+1,t => do
    if let some rest := take [.word "$DONE",.lp,.rp,.semi,.rc] t then
      return ([],rest)
    let (test,t) ← condition vars t
    let (tests,t) ← conditions vars n t
    return (test :: tests,t)

def notice (vars : Names) (ts : Tokens) : Option (Notice × Tokens) := do
  let t ← enter ts
  if let some (msg,t) := complaint t then return (.failed msg,← take [.rc] t)
  let (tests,t) ← conditions vars 9 t
  guard (!tests.isEmpty)
  return (.guarded tests,t)

def pair {α : Type} (p : String) (read : Reader α) (ts : Tokens) :
    Option ((α × α) × Tokens) := do
  let (y,t) ← read (← take [.word p,.dot,.word "then",.lp] ts)
  let (n,t) ← read (← take [.comma] t)
  return ((y,n),← take [.rp,.semi] t)

def siblings (ts : Tokens) : Option File := do
  let ((vars,seed),t) ← names ts
  let ((yes,no),t) ← pair vars.source (increment vars) t
  let ((ok,bad),[]) ← pair vars.source (notice vars) t | none
  return .siblings seed ⟨yes,no,ok,bad⟩

end JsProof.Test262.PromiseTail.Read
