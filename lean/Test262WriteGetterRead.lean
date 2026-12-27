import Test262WriteIteratorRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
Own getters with a single append to a captured array. Getter bodies
remain unevaluated during property definition. A new symbol key is
allocated each time the defining statement runs.
-/
open JsProof.Test262.Destructuring.Read
namespace Decode

def recording (ts : Tokens) : Option (List Instruction × Tokens) := do
  let (x,more) ← variableId (← take [.lc] ts)
  let (v,tail) ← literal (← take [.dot,.word "push",.lp] more)
  let tail ← take [.rp] tail
  return ([.append x v],← take [.rc] (optSemi tail))

def ownGetter (x : String) (ts : Tokens) : Option (Preparation × Tokens) := do
  let (k,tail) ← key (← take [.word "get"] ts)
  let (code,rest) ← recording (← take [.lp,.rp] tail)
  return (.getter x (.key k) code true,rest)

def getterKey : Preparation → Option Key
  | .getter _ (.key k) .. => some k
  | _ => none

def getterObject (ts : Tokens) : Option (List Preparation × Tokens) := do
  let (x,more) ← variableId ts
  let some (⟨.word "get",_⟩ :: _) := take [.eq,.lc] more | none
  let rest ← take [.eq,.lc] more
  let (setup,tail) ← items .rc none (ownGetter x) (rest.length+1) rest
  guard (distinct (setup.filterMap getterKey))
  return (.reserve x :: .action (.declare x false (.object [])) :: setup,← take [.semi] tail)

def defineGetter (ts : Tokens) : Option (Preparation × Tokens) := do
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp] ts
  let (x,⟨.comma,_⟩ :: more) ← variableId ts | none
  let (k,tail) ← (match more with
    | ⟨.word "Symbol",_⟩ :: _ => do
      let (.freshSymbol,rest) ← expr more | none
      return (Property.computed .freshSymbol,rest)
    | _ => do
      let (key,tail) ← key more
      -- A word at this position denotes a variable, not a literal key.
      if let ⟨.word _,_⟩ :: _ := more then none
      return (Property.key key,tail))
  let ⟨.arrow,false⟩ :: tail ← take [.comma,.lc,.word "get",.colon,.lp,.rp] tail | none
  let (code,rest) ← recording tail
  let (visible,rest) ← boolean (← take [.comma,.word "enumerable",.colon] rest)
  return (.getter x k code visible,← take [.rc,.rp,.semi] rest)

def keyList (ts : Tokens) : Option (Observation × Tokens) := do
  let (dest,more) ← variableId (← take [.word "var"] ts)
  let (src,tail) ← variableId (← take [.eq,.word "Object",.dot,.word "getOwnPropertyNames",.lp] more)
  return (.ownNames dest src,← take [.rp,.semi] tail)

def keyCount (ts : Tokens) : Option (Observation × Tokens) := do
  let ts ← take [.word "Object",.dot,.word "keys",.lp] ts
  let (src,more) ← variableId ts
  let ⟨.number n,_⟩ :: tail ← take [.rp,.dot,.word "length",.comma] more | none
  return (.keysLength src n,tail)

end Decode

end JsProof.Test262.Destructuring.Write
