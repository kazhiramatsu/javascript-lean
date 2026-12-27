import Test262BindingRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

namespace Read

def returned : Tokens → Option Tokens
  | ⟨.word "return",_⟩ :: t@⟨_,false⟩ :: ts => some (t :: ts)
  | _ => none

def boolean : Reader Bool
  | ⟨.word "true",_⟩ :: rest => some (true,rest)
  | ⟨.word "false",_⟩ :: rest => some (false,rest)
  | _ => none

def throwStatement := Runtime.Parse.exception false

def nextCode (ts : Tokens) : Option (Next × Tokens) := do
  if let some (e,rest) := throwStatement ts then return (.raise e,rest)
  let ts ← returned ts
  if let some ts := take [.lc,.word "value",.colon] ts then
    let (v,ts) ← ref ts
    let ts ← take [.comma,.word "done",.colon] ts
    let (done,ts) ← boolean ts
    let rest ← take [.rc,.semi] ts
    return (.pair done v,rest)
  let (x,rest) ← variableId ts
  return (.result x, ← take [.semi] rest)

def returnCode (ts : Tokens) : Option (ReturnMethod × Tokens) := do
  if let some (e,rest) := throwStatement ts then return (.raise e,rest)
  if let some (⟨.word "null",_⟩ :: ⟨.semi,_⟩ :: rest) := returned ts then return (.invalid,rest)
  let (x,ts) ← variableId ts
  let ts ← take [.addEq,.number 1,.semi] ts
  let ts ← returned ts
  return (.count x,← take [.lc,.rc,.semi] ts)

def userMethod (ts : Tokens) : Option (IteratorMethod × Tokens) := do
  let ts ← take [.eq,.word "function",.lp,.rp,.lc] ts
  if let some (e,rest) := throwStatement ts then
    return (.raise e,← take [.rc,.semi] rest)
  let ts ← returned ts
  let ts ← take [.lc,.word "next",.colon,.word "function",.lp,.rp,.lc] ts
  let (next,⟨.rc,_⟩ :: tail) ← nextCode ts | none
  let (method,more) ← (match tail with
    | ⟨.comma,_⟩ :: xs => do
      let xs ← take [.word "return",.colon,.word "function",.lp,.rp,.lc] xs
      let (m,⟨.rc,_⟩ :: rest) ← returnCode xs | none
      return (m,rest)
    | _ => some (.absent,tail))
  let rest ← take [.rc,.semi,.rc,.semi] more
  return (.create next method,rest)

def yieldValue : Reader Yield
  | ⟨.word "this",false⟩ :: ⟨.lb,_⟩ :: ⟨.number i,_⟩ :: ⟨.rb,_⟩ :: rest =>
    some (.atIndex i,rest)
  | t@⟨_,false⟩ :: ts => do
    let (v,rest) ← literal (t :: ts)
    return (.constant v,rest)
  | _ => none

def replacement : Nat → Reader (List (Nat × Yield))
  | 0, _ => none
  | _+1, ⟨.rc,_⟩ :: ⟨.semi,_⟩ :: rest => some ([],rest)
  | n+1, ts => do
    let ⟨.number i,_⟩ :: more ← take [.word "if",.lp,.word "this",.dot,.word "length",.word ">"] ts
      | none
    let ts ← take [.rp,.lc,.word "yield"] more
    let (v,ts) ← yieldValue ts
    let ts ← take [.semi,.rc] ts
    let (xs,tail) ← replacement n ts
    return ((i,v) :: xs,tail)

def symbolIterator := take [.lb,.word "Symbol",.dot,.word "iterator",.rb]
def arrayPrototype := take [.word "Array",.dot,.word "prototype"]

def setupItem : Reader Setup
  | ⟨.word "delete",_⟩ :: ts => do
    let ts ← symbolIterator (← arrayPrototype ts)
    return (.arrayMethod .deleted, ← take [.semi] ts)
  | t@⟨.word "Array",_⟩ :: ts => do
    let ts ← symbolIterator (← arrayPrototype (t :: ts))
    let ts ← take [.eq,.word "function",.star,.lp,.rp,.lc] ts
    let (xs,rest) ← replacement (ts.length+1) ts
    return (.arrayMethod (.replaced xs),rest)
  | ⟨.word "Object",_⟩ :: ts => do
    let ts ← take [.dot,.word "defineProperty",.lp] ts
    let (x,⟨.comma,_⟩ :: ⟨.str units,_⟩ :: more) ← variableId ts | none
    let k ← stringName units
    let ts ← take [.comma,.lc,.word "value",.colon] more
    let (v,ts) ← literal ts
    let ts ← take [.comma,.word "enumerable",.colon,.word "false"] ts
    return (.hidden x (.name k) v,← take [.rc,.rp,.semi] ts)
  | ⟨.word "function",_⟩ :: ts => do
    let (gen,ts) ← star ts
    let (x,ts) ← variableId ts
    let (fn,tail) ← fnBody gen ts
    return (.routine x fn,optSemi tail)
  | ⟨.word k,_⟩ :: ⟨.word name,_⟩ :: ⟨.eq,_⟩ :: ts => do
    guard ((k = "var" || k = "let") && variableName name)
    let (v,⟨.semi,_⟩ :: rest) ← expr ts | none
    return (.declare name (k == "let") v,rest)
  | ⟨.word name,_⟩ :: ts => do
    guard (variableName name)
    if let some rest := take [.dot,.word "next",.lp,.rp,.semi] ts then
      return (.advance name,rest)
    let (method,tail) ← userMethod (← symbolIterator ts)
    return (.iterator name method,tail)
  | _ => none

def setup : Nat → Reader (List Setup)
  | 0, _ => none
  | n+1, ts => do
    let some (action,more) := setupItem ts | return ([],ts)
    let (xs,rest) ← setup n more
    return (action :: xs,rest)

end Read

end JsProof.Test262.Destructuring
