import Test262ThrowTypeSyntax

/-!
The closed descriptor test grammar retains local names, fields,
expected attributes, restore requests and references. Only an
unbroken return can read a restricted property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

namespace Read

def take : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def localName : Reader String
  | ⟨.word x,_⟩::ts =>
    if Realm.scriptIdentifier x && x != "WellKnownIntrinsicObjects" &&
        x != "getWellKnownIntrinsicObject" then some (x,ts) else none
  | _ => none

def literal : Reader Name
  | ⟨.str s,_⟩::ts =>
    if s = ascii "caller" then some (.caller,ts)
    else if s = ascii "arguments" then some (.arguments,ts)
    else none
  | _ => none

def boolean : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def receiver : List Kind := [.word "Function",.dot,.word "prototype"]

def path (ts : Tokens) : Option (Name × Tokens) := do
  let ts ← take (receiver ++ [.dot]) ts
  if let some rest := take [.word "arguments"] ts then return (.arguments,rest)
  return (.caller,← take [.word "caller"] ts)

def operand (ts : Tokens) : Option (Term × Tokens) := do
  if let ⟨.str s,_⟩::rest := ts then return (.literal s,rest)
  let marker := take [.word "typeof"] ts
  let (x,ts) ← localName (marker.getD ts)
  if let some rest := take [.dot,.word "get"] ts then
    return (.field x .getter marker.isSome,rest)
  if let some rest := take [.dot,.word "set"] ts then
    return (.field x .setter marker.isSome,rest)
  guard marker.isNone
  return (.binding x,ts)

def same (ts : Tokens) : Option ((Term × Term) × Tokens) := do
  let (a,ts) ← operand (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (b,ts) ← operand (← take [.comma] ts)
  let ts := match ts with
    | ⟨.comma,_⟩::⟨.str _,_⟩::tail => tail
    | _ => ts
  return ((a,b),← take [.rp,.semi] ts)

def declaration : Reader String
  | ⟨.word "const",_⟩ :: ts | ⟨.word "var",_⟩ :: ts => do
    let (x,tail) ← localName ts
    guard (x != "eval" && x != "arguments")
    return (x,tail)
  | _ => none

def unmapped (ts : Tokens) : Option (Command × Tokens) := do
  let (x,ts) ← declaration ts
  let ts ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "function",.lp,.rp,.lc,.str (ascii "use strict"),.semi,.word "return"] ts
  guard (!ts.head?.any (fun t => t.line))
  return (.unmapped x,← take [.word "arguments",.semi,.rc,.lp,.rp,.comma,.str (ascii "callee"),
    .rp,.dot,.word "get",.semi] ts)

def capture (ts : Tokens) : Option (Command × Tokens) := do
  let (x,ts) ← declaration ts
  let ts ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ts
  let (k,ts) ← literal (← take (receiver ++ [.comma]) ts)
  return (.capture x k,← take [.rp,.semi] ts)

def verify (ts : Tokens) : Option (Command × Tokens) := do
  let ts ← take [.word "verifyProperty",.lp] ts
  let (k,ts) ← literal (← take (receiver ++ [.comma]) ts)
  let (e,ts) ← boolean (← take [.comma,.lc,.word "enumerable",.colon] ts)
  let (c,ts) ← boolean (← take [.comma,.word "configurable",.colon] ts)
  let (restore,ts) ← boolean (← take [.rc,.comma,.lc,.word "restore",.colon] ts)
  return (.verify k e c restore,← take [.rc,.rp,.semi] ts)

def collect (ts : Tokens) : Option (Command × Tokens) := do
  let (x,ts) ← localName (← take [.word "var"] ts)
  let (p,ts) ← localName (← take [.semi,.word "WellKnownIntrinsicObjects",.dot,
      .word "forEach",.lp,.word "function",.lp] ts)
  guard (p != x)
  let ts ← take [.rp,.lc,.word "if",.lp,.word p,.dot,.word "name",.same,
      .str intrinsicName,.rp,.lc,.word x,.eq,.word p,.dot,.word "value",.semi,
      .rc,.rc,.rp,.semi] ts
  return (.collect x p,ts)

def conditional (ts : Tokens) : Option (Command × Tokens) := do
  let (x,ts) ← localName (← take [.word "if",.lp] ts)
  let ((a,b),ts) ← same (← take [.rp,.lc] ts)
  return (.whenReady x a b,← take [.rc] ts)

def access (ts : Tokens) : Option (Command × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function"] ts
  let (fn,ts) := match localName ts with
    | none => (none,ts)
    | some (x,rest) => (some x,rest)
  let ts ← take [.lp,.rp,.lc] ts
  if let some rest := take [.word "return"] ts then
    guard (!rest.head?.any (fun t => t.line))
    let (k,rest) ← path rest
    return (.access k .get,← take [.semi,.rc,.rp,.semi] rest)
  let (k,ts) ← path ts
  let ts ← take [.eq] ts
  if let some rest := take [.word "arguments"] ts then
    return (.access k .setArguments,← take [.semi,.rc,.rp,.semi] rest)
  let some x := fn | none
  return (.access k (.setFunction x),← take [.word x,.semi,.rc,.rp,.semi] ts)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some c := capture ts then return c
  if let some c := unmapped ts then return c
  if let some c := verify ts then return c
  if let some c := collect ts then return c
  if let some c := conditional ts then return c
  if let some c := access ts then return c
  let ((a,b),tail) ← same ts
  return (.same a b,tail)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,tail) ← command ts
    return c::(← commands n tail)

end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands 32 ts⟩
end JsProof.Test262.ThrowType
