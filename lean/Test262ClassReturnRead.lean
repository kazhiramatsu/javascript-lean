import Test262ClassReturnSyntax

/-!
The constructor language separates return completions from thrown values.
Line breaks after throw, before an arrow, before a postfix increment, or
between return and a value are rejected. Constructor statements are read
completely even when an earlier return makes them unreachable.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

namespace Reader

abbrev Parse (A : Type) := Tokens → Option (A × Tokens)

def eat (tag : Tag) : Tokens → Option Tokens
  | t::ts => if t.lexeme = tag then some ts else none
  | [] => none

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | t::tags,ts => do take tags (← eat t ts)

def inlineToken : Tokens → Option Tokens
  | ⟨k,false⟩::ts => some (⟨k,false⟩::ts)
  | _ => none

def word : Parse String
  | ⟨.word x,_⟩::ts => some (x,ts)
  | _ => none

def localId (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (lower x)
  return (x,rest)

def classId (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (upper x)
  return (x,rest)

def nat : Parse Nat
  | ⟨.number n,_⟩::rest => some (n,rest)
  | _ => none

def literal : Parse Datum
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | _ => none

def expected : Parse ErrorKind
  | ⟨.word "ReferenceError",_⟩::ts => some (.reference,ts)
  | ⟨.word "TypeError",_⟩::ts => some (.typeError,ts)
  | ⟨.word "Test262Error",_⟩::ts => some (.harness,ts)
  | _ => none

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

def arrow (ts : Tokens) : Option Tokens := do
  eat .arrow (← inlineToken (← take [.lp,.rp] ts))

def callSuper := take [.word "super",.lp,.rp]

def closure (ts : Tokens) : Option (Stored × Tokens) := do
  let (location,rest) ← if let some tail := eat (.word "var") ts then do
    let (name,more) ← localId tail
    pure (Stored.variable name,more)
  else do
    let (name,tail) ← localId ts
    let (method,more) ← localId (← eat .dot tail)
    pure (Stored.property name method,more)
  let tail ← callSuper (← arrow (← eat .eq rest))
  return (location,← eat .semi tail)

def returns (ts : Tokens) : Option (Term × Tokens) := do
  if let some tail := eat .semi ts then return (.literal .undef,tail)
  let rest ← inlineToken ts
  if let some tail := take [.word "this",.semi] rest then return (.self,tail)
  if let some tail := take [.word "Symbol",.lp,.rp,.semi] rest then return (.symbol,tail)
  if let some tail := take [.lc,.rc,.semi] rest then return (.fresh none,tail)
  if let some (v,tail) := literal rest then return (.literal v,← eat .semi tail)
  let (dest,tail) ← localId rest
  return (.fresh (some dest),← take [.eq,.lc,.rc,.semi] tail)

def increment (ts : Tokens) : Option (String × Tokens) := do
  if let some rest := eat .increment ts then
    let (x,rest) ← localId rest
    return (x,← eat .semi rest)
  let (x,rest) ← localId ts
  if let some tail := take [.addEq,.number 1,.semi] rest then return (x,tail)
  return (x,← take [.increment,.semi] (← inlineToken rest))

def assertion (ts : Tokens) : Option (Op × Tokens) := do
  if let some tail := take [.dot,.word "sameValue",.lp] ts then
    let (x,tail) ← localId tail
    let (n,tail) ← nat (← eat .comma tail)
    return (.check x n,← message tail)
  let (error,tail) ← expected (← take [.dot,.word "throws",.lp] ts)
  let tail ← arrow (← eat .comma tail)
  if let some rest := take [.lc,.word "this",.semi,.rc] tail then
    return (.test error .readThis,← message rest)
  return (.test error .invokeSuper,← message (← callSuper tail))

def operation : Parse Op
  | ⟨.word "return",_⟩::ts => do
    let (value,rest) ← returns ts
    return (.returns value,rest)
  | ⟨.word "throw",_⟩::ts => do
    return (.throwNull,← take [.word "null",.semi] (← inlineToken ts))
  | ⟨.word "assert",_⟩::ts => assertion ts
  | ⟨.word "super",_⟩::ts => do
    return (.invoke none,← take [.lp,.rp,.semi] ts)
  | ts => do
    if let some (x,rest) := increment ts then return (.increment x,rest)
    let (x,rest) ← localId ts
    return (.invoke (some x),← take [.lp,.rp,.semi] rest)

def straight : Nat → Parse (List Op)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (op,rest) ← operation ts
    let (more,tail) ← straight n rest
    return (op::more,tail)

def attempt (ts : Tokens) : Option (Step × Tokens) := do
  let (body,rest) ← straight 12 (← eat .lc ts)
  let (handler,rest) ← if let some tail := take [.word "catch",.lp] rest then do
    let (x,tail) ← localId tail
    let (ops,more) ← straight 12 (← take [.rp,.lc] tail)
    pure (some (x,ops),more)
  else some (none,rest)
  let (finalizer,tail) ← if let some tail := take [.word "finally",.lc] rest then do
    let (ops,more) ← straight 12 tail
    pure (some ops,more)
  else some (none,rest)
  guard (handler.isSome || finalizer.isSome)
  return (.attempt ⟨body,handler,finalizer⟩,tail)

def loop (ts : Tokens) : Option (Step × Tokens) := do
  let (x,rest) ← localId (← take [.lp,.word "var"] ts)
  let (iter,rest) ← localId (← eat (.word "of") rest)
  let (v,tail) ← returns (← take [.rp,.lc,.word "return"] rest)
  return (.forOf x iter v,← eat .rc tail)

def step : Parse Step
  | ⟨.word "try",_⟩::rest => attempt rest
  | ⟨.word "for",_⟩::rest => loop rest
  | ts => do
    let (op,rest) ← operation ts
    return (.perform op,rest)

def steps : Nat → Parse (List Step)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (action,rest) ← step ts
    let (more,tail) ← steps n rest
    return (action::more,tail)

def constructor (ts : Tokens) : Option (Constructor × Tokens) := do
  let rest ← take [.word "constructor",.lp,.rp,.lc] ts
  let alias := closure rest
  let (ops,tail) ← steps 20 ((alias.map Prod.snd).getD rest)
  return (⟨alias.map Prod.fst,ops⟩,tail)

end Reader
end JsProof.Test262.Classes.Derived
