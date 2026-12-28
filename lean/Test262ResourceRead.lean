import Test262ResourceSyntax

/-! The constructor chooses one family. Method names, prototypes,
receiver variables, argument order, assertions and the entire suffix
are recovered from the executable source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.ResourceStack
open Objects

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (assertionEnd)

def args (k : Family) (name : String) (t : Tokens) : Option (Method × Tokens) := do
  if name = k.dispose then return (.dispose,t)
  if name = "move" then return (.move,t)
  let (x,t) ← arg t
  if name = "use" then return (.use x,t)
  if name = "defer" then return (.defer x,t)
  guard (name = "adopt")
  let (fn,t) ← arg (← take [.comma] t)
  return (.adopt x fn,t)

def invoke (k : Family) (ts : Tokens) : Option ((String × Method) × Tokens) := do
  let (x,t) ← refName ts
  let (name,t) ← word (← take [.dot] t)
  let (op,t) ← args k name (← take [.lp] t)
  return ((x,op),← take [.rp] t)

def expr (k : Family) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some ((x,m),t) := invoke k ts then return (.invoke x m,t)
  if let some (x,t) := refName ts then
    if let some t := take [.dot,.word "disposed"] t then return (.field x,t)
  if let some t := take [.word "Object",.dot,.word "isExtensible",.lp] ts then
    let (x,t) ← refName t
    return (.extensible x,← take [.rp] t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    guard (k = .async)
    let ((x,.dispose),t) ← invoke k t | none
    return (.promiseProto x,← take [.rp] t)
  let (a,t) ← arg ts
  return (.arg a,t)

def expect (ts : Tokens) : Option (Expected × Tokens) := do
  if let some t := take [.word "Promise",.dot,.word "prototype"] ts then
    return (.promiseProto,t)
  let (a,t) ← scalar ts
  return (.scalar a,t)

def assertion (k : Family) (t : Tokens) : Option (Command × Tokens) := do
  if let some more := take [.dot,.word "sameValue",.lp] t then
    let (a,t) ← expr k more
    let (b,t) ← expect (← take [.comma] t)
    return (.same a b,← assertionEnd t)
  if let some more := take [.dot,.word "throws",.lp] t then
    let (name,t) ← word more
    let error ← match name with
      | "ReferenceError" => some Resources.Failure.referenceError
      | "TypeError" => some Resources.Failure.typeError
      | _ => none
    let ((x,m),t) ← invoke k (← take [.comma,.word "function",.lp,.rp,.lc] t)
    return (.throws x m error,← assertionEnd (← take [.semi,.rc] t))
  let (x,t) ← refName (← take [.lp] t)
  if let some t := take [.word "!=="] t then
    let (y,t) ← refName t
    return (.distinct x y,← assertionEnd t)
  let t ← take [.word "instanceof",.word k.name] t
  return (.instance x,← assertionEnd t)

def command (k : Family) (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "var"] ts then
    let (name,t) ← refName t
    let (rhs,t) ← expr k (← take [.eq] t)
    return (.bind name rhs,← take [.semi] t)
  if let some t := take [.word "assert"] ts then return ← assertion k t
  let ((x,m),t) ← invoke k ts
  return (.discard x m,← take [.semi] t)

def commands (k : Family) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← command k ts
    return c :: (← commands k n t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (name,t) ← Read.refName (← ProtoRealm.Read.take [.word "var"] ts)
  let (ctor,t) ← ProtoRealm.Read.word (← ProtoRealm.Read.take [.eq,.word "new"] t)
  let k ← familyOf ctor
  let t ← ProtoRealm.Read.take [.lp,.rp,.semi] t
  let cs ← Read.commands k t.length t
  guard (!cs.isEmpty)
  return ⟨k,name,cs⟩

end JsProof.Test262.ResourceStack
