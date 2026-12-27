import Test262WriteRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
A named iterator object is allocated once and returned by reference on
each call to the iterator method. Read both method bodies before any call.
The restricted close method can record its receiver and arguments, return
a fresh object or a primitive, or construct and throw an error.
-/
open JsProof.Test262.Destructuring.Read
namespace Decode

def incremented (ts : Tokens) : Option (String × Tokens) := do
  let (x,tail) ← variableId ts
  return (x,← take [.addEq,.number 1,.semi] tail)

def countedBody (x : String) (ts : Tokens) : Option (StepResult × Tokens) := do
  if let some (e,tail) := throwStatement ts then return (.raise e,tail)
  let ts ← take [.lc] (← returned ts)
  let withCount := take [.word "value",.colon,.word x,.comma] ts
  let ts ← take [.word "done",.colon] (withCount.getD ts)
  if let some (done,tail) := boolean ts then
    guard withCount.isNone
    let rest := (take [.comma,.word "value",.colon,.word "undefined"] tail).getD tail
    return (.constant done,← take [.rc,.semi] rest)
  let ⟨.number limit,_⟩ :: tail ← take [.word x,.word ">"] ts | none
  return (.past limit withCount.isSome,← take [.rc,.semi] tail)

def interruptAt (x : String) (ts : Tokens) : Option ((Nat × Error) × Tokens) := do
  let ⟨.number n,_⟩ :: more ← take [.word "if",.lp,.word x,.same] ts | none
  let (e,tail) ← throwStatement (← take [.rp,.lc] more)
  return ((n,e),← take [.rc] tail)

def methodBody (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word name] ts
  let ts := (take [.colon,.word "function"] ts).getD ts
  take [.lp,.rp,.lc] ts

def stepMethod (ts : Tokens) : Option (Next × Tokens) := do
  let some more := methodBody "next" ts
    | return (.missing,ts)
  if let some (e,tail) := throwStatement more then
    return (.raise e,← take [.rc,.comma] tail)
  if let some (x,tail) := incremented more then
    let early := interruptAt x tail
    let (result,rest) ← countedBody x ((early.map Prod.snd).getD tail)
    return (.counted x (early.map Prod.fst) result,← take [.rc,.comma] rest)
  let (done,rest) ← boolean (← take [.lc,.word "done",.colon] (← returned more))
  return (.pair done (.const .undef),← take [.rc,.semi,.rc,.comma] rest)

def receiverAndArgs (ts : Tokens) : Option ((String × String) × Tokens) := do
  let (dest,tail) ← variableId ts
  let (args,rest) ← variableId (← take [.eq,.word "this",.semi] tail)
  return ((dest,args),← take [.eq,.word "arguments",.semi] rest)

def returnEnd (ts : Tokens) : Option (ReturnExit × Tokens) := do
  if let some (e,tail) := throwStatement ts then return (.raise e,tail)
  if let ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word x,_⟩ :: more := ts then
    guard (Realm.freshError x)
    return (.raise (.user x),← take [.lp,.rp,.semi] more)
  if let some more := returned ts then
    if let some tail := take [.lc,.rc,.semi] more then return (.object,tail)
    return (.other,← take [.word "null",.semi] more)
  return (.other,ts)

def returnMethod (ts : Tokens) : Option (ReturnCode × Tokens) := do
  let ts ← methodBody "return" ts
  let increment := incremented ts
  let ts := (increment.map Prod.snd).getD ts
  let captures := receiverAndArgs ts
  let (exit,tail) ← returnEnd ((captures.map Prod.snd).getD ts)
  let rest ← take [.rc] tail
  return ({counter := increment.map Prod.fst, capture := captures.map Prod.fst, exit},rest)

def iteratorObject (ts : Tokens) : Option (List Preparation × Tokens) := do
  let (x,more) ← variableId ts
  let (step,more) ← stepMethod (← take [.eq,.lc] more)
  let (code,tail) ← returnMethod more
  let rest ← take [.rc,.semi] ((take [.comma] tail).getD tail)
  return ([.reserve x,.iterator x step code],rest)

def forwarded (ts : Tokens) : Option (Preparation × Tokens) := do
  let (x,more) ← variableId ts
  let tail ← take [.eq,.word "function",.lp,.rp,.lc] (← symbolIterator more)
  let (target,rest) ← variableId (← returned tail)
  return (.action (.iterator x (.forward target)),← take [.semi,.rc,.semi] rest)

def userErrorDeclaration (ts : Tokens) : Option (Preparation × Tokens) := do
  let ⟨.word "function",_⟩ :: ⟨.word name,_⟩ :: tail := ts | none
  guard (Realm.freshError name)
  let rest ← take [.lp,.rp,.lc,.rc] tail
  return (.action (.routine name ⟨false,[]⟩),optSemi rest)

end Decode

end JsProof.Test262.Destructuring.Write
