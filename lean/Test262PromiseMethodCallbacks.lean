import Test262PromiseMethodLex

/-! Names of resolving functions are positional. Reading or reassigning a
    shadowed global through a resolver parameter is outside the language.
    A callback tests its real argument, the global bound object, or both.
    Resolve, reject, return and throw keep distinct syntactic meanings. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod

def formals : Reader (List String)
  | ⟨.rp,_⟩ :: rest => some ([],rest)
  | ts => do
    let (a,tail) ← variableId ts
    if let some rest := take [.rp] tail then return ([a],rest)
    let (b,rest) ← variableId (← take [.comma] tail)
    guard (a != b)
    return ([a,b],← take [.rp] rest)

def readCall (s : Scope) : Reader Call
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ ::
      ⟨.word "this",_⟩ :: ⟨.comma,_⟩ :: ts => do
    let (x,tail) ← expr s ts
    return (.receiver x,← message tail)
  | ts@(⟨.word "assert",_⟩ :: _) | ts@(⟨.word "checkSequence",_⟩ :: _) => do
    let (test,tail) ← checkTest s ts
    return (.test test,tail)
  | ⟨.word "return",_⟩ :: ⟨.word name,false⟩ :: ⟨.lp,_⟩ :: ts => do
    guard (s.blocked.contains name)
    let (x,rest) ← argument s ts
    let last@⟨.rc,_⟩ :: tail ← take [.semi] rest | none
    return (.invoke (s.blocked.tail.head? == some name) x,last :: tail)
  | ⟨.word "throw",_⟩ :: ts => do
    guard (sameLine ts)
    let (x,rest) ← expr s ts
    return (.raise x,← take [.semi] rest)
  | ⟨.word name,_⟩ :: ⟨.eq,_⟩ :: ⟨.word arg,_⟩ :: ⟨.semi,_⟩ :: ts => do
    guard (s.free name && s.blocked.contains arg)
    return (.save name (s.blocked.tail.head? == some arg),ts)
  | ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard (s.blocked.contains name)
    let (x,rest) ← argument s ts
    return (.invoke (s.blocked.tail.head? == some name) x,← take [.semi] rest)
  | ts => do
    let (x,rest) ← pushValue s ts
    return (.push x,rest)

def executor (s : Scope) (ts : Tokens) : Option (List Call × Tokens) := do
  let (names,tail) ← formals (← take [.word "function",.lp] ts)
  block (readCall { s with blocked := names }) (tail.length+1) (← take [.lc] tail)

def condition (s : Scope) : Reader Test
  | ⟨.bang,_⟩ :: ts => do
    let (x,rest) ← expr s ts
    return (.truth x,rest)
  | ts => do
    let (x,tail) ← expr s ts
    if let some rest := take [.dot,.word "constructor",.word "!==",.word "TypeError"] tail then
      return (.typeError x,rest)
    let (y,rest) ← expr s (← take [.word "!=="] tail)
    return (.strict x y,rest)

def command (s : Scope) : Reader Command
  | ⟨.word "if",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (check,tail) ← condition s ts
    let ⟨.str msg,_⟩ :: more ← take [.rp,.lc,.word "$DONE",.lp] tail | none
    let rest ← take [.rp,.semi,.word "return",.semi,.rc] more
    return (.unless check msg,rest)
  | ts@(⟨.word "assert",_⟩ :: _) | ts@(⟨.word "checkSequence",_⟩ :: _) => do
    let (test,tail) ← checkTest s ts
    return (.assert test,tail)
  | ⟨.word "$DONE",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (x,rest) ← argument s ts
    return (.report x,← take [.semi] rest)
  | ⟨.word "return",_⟩ :: ⟨.semi,_⟩ :: ts => some (.exit false undefined,ts)
  | ⟨.word action,_⟩ :: ts =>
    if action == "return" || action == "throw" then do
      guard (sameLine ts)
      let (x,rest) ← expr s ts
      return (.exit (action == "throw") x,← take [.semi] rest)
    else do
      let (x,rest) ← pushValue s (⟨.word action,false⟩ :: ts)
      return (.push x,rest)
  | _ => none

def handler (s : Scope) : Reader Handler
  | ⟨.word "$DONE",_⟩ :: rest => some (.done,rest)
  | ⟨.word "function",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (xs,tail) ← formals ts
    guard (xs.length ≤ 1)
    let scope := { s with callback := true, argument := xs.head? }
    let (actions,tail) ← block (command scope) (tail.length+1) (← take [.lc] tail)
    return (.callback actions,tail)
  | ts => do
    let (_,tail) ← literal ts
    return (.absent,tail)

def oneHandler (s : Scope) : Reader Handler
  | ⟨.rp,_⟩ :: tail => some (.absent,tail)
  | ts => do
    let (h,tail) ← handler s ts
    return (h,← take [.rp] tail)

def link (s : Scope) (name : String) (ts : Tokens) : Option (Link × Tokens) := do
  if name == "catch" then
    let (err,tail) ← oneHandler s ts
    return (.thenPair .absent err,tail)
  if name == "finally" then
    let (f,tail) ← oneHandler s ts
    return (.cleanup f,tail)
  guard (name == "then")
  if let some rest := take [.rp] ts then return (.thenPair .absent .absent,rest)
  let (ok,tail) ← handler s ts
  if let some more := take [.comma] tail then
    let (err,rest) ← handler s more
    return (.thenPair ok err,← take [.rp] rest)
  return (.thenPair ok .absent,← take [.rp] tail)

def links (s : Scope) : Nat → Reader (List Link)
  | 0,_ => none
  | n+1,⟨.dot,_⟩ :: ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (f,rest) ← link s name ts
    let (tail,more) ← links s n rest
    return (f :: tail,more)
  | _+1,ts => some ([],ts)

end JsProof.Test262.PromiseMethod
