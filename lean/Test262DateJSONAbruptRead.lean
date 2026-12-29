import Test262DateJSONAbruptRun
import Test262DateUnboundRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONAbrupt
open Objects Objects.Dates
open JsProof.Test262.Runtime (Tokens)
open GeneratorMeta (key)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text endAssert)

abbrev lexAll := DateAppearance.lexAll

def introduction : Reader String := fun ts => do
  let (name,t) ← localName (← take [.word "var"] ts)
  guard (DateUnbound.safe name)
  return (name,← take [.eq] t)

def method := [Runtime.Lexeme.word "Date",.dot,.word "prototype",.dot,.word "toJSON"]

def alias : Reader (Option String) := fun ts => do
  let (name,t) ← introduction ts
  if let some rest := take (method ++ [.semi]) t then return (some name,rest)
  return (none,ts)

def field : Reader Key
  | ⟨.word "valueOf",_⟩::t => some (Conversion.valueOfKey,t)
  | ⟨.word "toString",_⟩::t => some (Conversion.toStringKey,t)
  | ⟨.word "toISOString",_⟩::t => some (ToJSON.isoKey,t)
  | _ => none

def object : Reader Receiver := fun ts => do
  if let some t := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp] ts then
    return (.bare,t)
  let t ← take [.lc] ts
  let getKey := take [.word "get"] t
  let (k,t) ← field (getKey.getD t)
  let t := if getKey.isSome then t else (take [.colon,.word "function"] t).getD t
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  let ⟨.word "new",false⟩::t := t | none
  let t ← take [.word "Test262Error",.lp] t
  let (s,t) := (text t).getD ([],t)
  let t ← take [.rp,.semi,.rc] t
  return (.literal k getKey.isSome s,← take [.rc] ((take [.comma] t).getD t))

def assertion (a : Option String) (x : String) : Reader Bool := fun ts => do
  let (err,t) ← word (← take [.semi,.word "assert",.dot,.word "throws",.lp] ts)
  guard (err == "Test262Error" || err == "TypeError")
  let t ← take [.comma,.word "function",.lp,.rp,.lc] t
  let t ← match a with
    | none => take method t
    | some alias => take [.word alias] t
  let t ← take [.dot,.word "call",.lp,.word x,.rp,.semi,.rc] t
  return (err == "Test262Error",← endAssert t)

def readRows (a : Option String) : Nat → List String → Tokens → Option (List Row)
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,seen,ts => do
    let (name,t) ← introduction ts
    guard (!seen.contains name && a != some name)
    let (r,t) ← object t
    let (expected,t) ← assertion a name t
    return ⟨r,expected⟩::(← readRows a fuel (name::seen) t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← alias ts
  let rows ← readRows a 8 [] t
  guard (!rows.isEmpty)
  return ⟨a.isSome,rows⟩

end JsProof.Test262.DateJSONAbrupt
