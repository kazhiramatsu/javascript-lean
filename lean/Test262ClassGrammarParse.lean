import Test262ClassGrammarRead

/-!
Observe own-property flags, identity and numeric values, and the pinned
property helper. The writable flag means the descriptor explicitly requires
true. Its absence selects the accessor probe. A probe must be the final action.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

namespace Reader

def keyText : Read Text
  | ⟨.text k,_⟩::rest => some (k,rest)
  | _ => none

def destination (ts : Tokens) : Option (Destination × Tokens) := do
  if let some tail := eat (.word "new") ts then
    let (x,rest) ← classId tail
    return (⟨x,.fresh⟩,← take [.lp,.rp] rest)
  let (x,rest) ← classId ts
  if let some tail := methodName "prototype" rest then return (⟨x,.proto⟩,tail)
  return (⟨x,.ctor⟩,rest)

def reference (ts : Tokens) : Option (Reference × Tokens) := do
  let (x,rest) ← classId ts
  let (name,rest) ← word (← eat .dot rest)
  if name == "prototype" then
    if let some tail := eat .dot rest then
      let (key,tail) ← word tail
      return (⟨⟨x,.proto⟩,key⟩,tail)
  return (⟨⟨x,.ctor⟩,name⟩,rest)

def right : Read Operand
  | ⟨.natural n,_⟩::ts => some (.number n,ts)
  | ts => do
    let (r,rest) ← reference ts
    return (.reference r,rest)

def endAssert (ts : Tokens) : Option Tokens := do eat .semi (← assertionEnd ts)

def assertion (ts : Tokens) : Option (Assertion × Tokens) := do
  if let some rest := eat .lp ts then
    let (dest,rest) ← destination rest
    let (key,rest) ← keyText (← take [.dot,.word "hasOwnProperty",.lp] rest)
    return (.own dest key,← endAssert (← eat .rp rest))
  let (name,rest) ← word (← eat .dot ts)
  guard (name == "sameValue" || name == "notSameValue")
  let (lhs,rest) ← reference (← eat .lp rest)
  let (rhs,rest) ← right (← eat .comma rest)
  return (.equal (name == "sameValue") lhs rhs,← endAssert rest)

def verify (ts : Tokens) : Option Assertion := do
  let (x,rest) ← classId (← eat .lp ts)
  let (key,rest) ← keyText (← take [.dot,.word "prototype",.comma] rest)
  let rest ← take [.comma,.lc] rest
  let w := take [.word "writable",.colon,.word "true",.comma] rest
  let tail ← take [.word "enumerable",.colon,.word "false",.comma,
    .word "configurable",.colon,.word "true"] (w.getD rest)
  let [] ← take [.rc,.rp,.semi] ((eat .comma tail).getD tail) | none
  return .verify x key w.isSome

def assertions : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,⟨.word "assert",_⟩::ts => do
    let (a,tail) ← assertion ts
    return a::(← assertions n tail)
  | _,⟨.word "verifyProperty",_⟩::ts => do return [← verify ts]
  | _,_ => none

end Reader

def parse (ts : Tokens) : Option Program := do
  let (classes,rest) ← Reader.declarations 12 ts
  guard (!classes.isEmpty && distinct classes)
  return ⟨classes,← Reader.assertions 32 rest⟩
end JsProof.Test262.Classes.Grammar
