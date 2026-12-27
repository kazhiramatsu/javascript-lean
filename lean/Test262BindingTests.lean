import Test262BindingSetup

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

namespace Read

def finishCall : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: tail => take [.rp,.semi] tail
  | ts => take [.rp,.semi] ts

def errorStart (ts : Tokens) : Option (Error × Tokens) := do
  let ⟨.word name,_⟩ :: more ← take [.word "assert",.dot,.word "throws",.lp] ts | none
  let e ← Runtime.errorName name
  let rest ← take [.comma,.word "function",.lp,.rp,.lc] more
  return (e,rest)

def errorEnd (ts : Tokens) : Option Tokens := do
  let ⟨.rc,_⟩ :: more := ts | none
  finishCall more

def assertion : Reader Test
  | ⟨.dot,_⟩ :: ⟨.word "throws",_⟩ :: ts => do
    let ts ← take [.lp,.word "ReferenceError",.comma,.word "function",.lp,.rp,.lc] ts
    let (x,⟨.semi,_⟩ :: rest) ← variableId ts | none
    return (.unresolved x,← errorEnd rest)
  | ⟨.dot,_⟩ :: ⟨.word "compareArray",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (x,more) ← variableId ts
    let ts ← take [.comma,.lb] more
    let (xs,tail) ← items .rb none ref (ts.length+1) ts
    return (.compareArray x xs,← finishCall tail)
  | ⟨.dot,_⟩ :: ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard (method = "sameValue" || method = "notSameValue")
    let (lhs,more) ← ref ts
    let (k,rest) ← (match more with
      | ⟨.dot,_⟩ :: ⟨.word name,_⟩ :: xs => do
        guard (fieldName name)
        return (some (Key.name name),xs)
      | ⟨.lb,_⟩ :: ⟨.number i,_⟩ :: ⟨.rb,_⟩ :: xs => some (some (.index i),xs)
      | _ => some (none,more))
    let ⟨.comma,_⟩ :: rest := rest | none
    let (rhs,tail) ← ref rest
    return (.compare (method == "sameValue") lhs k rhs,← finishCall tail)
  | ⟨.lp,_⟩ :: ⟨.word "Array",_⟩ :: ts => do
    let ts ← take [.dot,.word "isArray",.lp] ts
    let (x,⟨.rp,_⟩ :: tail) ← variableId ts | none
    return (.isArray x,← finishCall tail)
  | ⟨.lp,_⟩ :: ts => do
    let (x,rest) ← variableId ts
    return (.truth x, ← finishCall rest)
  | _ => none

def verification (ts : Tokens) : Option (Test × Tokens) := do
  let ⟨.lp,_⟩ :: more := ts | none
  let (x,⟨.comma,_⟩ :: ⟨.str units,_⟩ :: tail) ← variableId more | none
  let name ← stringName units
  let ts ← take [.comma,.lc,
    .word "enumerable",.colon,.word "true",.comma,
    .word "writable",.colon,.word "true",.comma,
    .word "configurable",.colon,.word "true",.comma,
    .word "value",.colon] tail
  let (value,⟨.rc,_⟩ :: rest) ← literal ts | none
  return (.property x (.name name) value,← finishCall rest)

def statement : Reader Test
  | ⟨.word "assert",_⟩ :: ts => assertion ts
  | ⟨.word "verifyProperty",_⟩ :: ts => verification ts
  | ⟨.word x,_⟩ :: ts => do
    guard (variableName x)
    if let some tail := take [.eq,.word x,.plus,.number 1,.semi] ts then
      return (.bump x,tail)
    if let some tail := take [.addEq,.number 1,.semi] ts then return (.bump x,tail)
    if let some tail := take [.eq,.word "true",.semi] ts then return (.flag x,tail)
    let tail ← take [.dot,.word "next",.lp,.rp,.semi] ts
    return (.advance x,tail)
  | _ => none

def tests : Nat → Reader (List Test)
  | 0, _ => none
  | _+1, [] => some ([],[])
  | _+1, t@⟨.rc,_⟩ :: ts => some ([], t :: ts)
  | n+1, ts => do
    let (item,rest) ← statement ts
    let (more,tail) ← tests n rest
    return (item :: more,tail)

def block (ts : Tokens) : Option (List Test × Tokens) := do
  let ⟨.lc,_⟩ :: more := ts | none
  let (body,⟨.rc,_⟩ :: rest) ← tests (more.length+1) more | none
  return (body,rest)

end Read

end JsProof.Test262.Destructuring
