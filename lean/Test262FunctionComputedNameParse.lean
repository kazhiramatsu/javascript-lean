import Test262FunctionComputedNameFields

/-! Object properties require comma separation. Class declarations retain line breaks for field ASI. The only external operations are the fixed descriptor accessor path and assert.sameValue. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open JsProof.Test262.Runtime (Tokens Lexeme)

def properties : Nat → Tokens → Option (List Entry × Tokens)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (x,t) ← property ts
    match t with
    | ⟨.rc,_⟩::tail => return ([x],tail)
    | ⟨.comma,_⟩::tail =>
      let (xs,endTokens) ← properties n tail
      return (x::xs,endTokens)
    | _ => none
  | _,_ => none

def elements : Nat → Tokens → Option (List Entry × Tokens)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (x,t) ← element ts
    let (xs,endTokens) ← elements n t
    return (x::xs,endTokens)
  | _,_ => none

def directKey : Tokens → Option (Label × Tokens)
  | ⟨.dot,_⟩::⟨.word x,_⟩::ts => do
    guard ((bytes x).head?.any idStart && (bytes x).all idPart)
    return (.text (ascii x),ts)
  | ts => computed ts

def accessorTarget : Tokens → Option (Location × Tokens)
  | ⟨.word "obj",_⟩::ts => some (.object,ts)
  | ⟨.word "dummy",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::ts => some (.prototype,ts)
  | _ => none

def access : Tokens → Option (Location × Label × FunctionMetadata.Channel × Tokens)
  | ⟨.word "Object",_⟩::ts => do
    let (owner,t) ← accessorTarget (← take [.dot,.word "getOwnPropertyDescriptor",.lp] ts)
    let (key,t) ← constant (← take [.comma] t)
    let ⟨.rp,_⟩::⟨.dot,_⟩::⟨.word k,_⟩::tail := t | none
    match k with
    | "get" => return (owner,key,.getter,tail)
    | "set" => return (owner,key,.setter,tail)
    | _ => none
  | ⟨.word x,_⟩::ts => do
    let (label,t) ← directKey ts
    match x with
    | "obj" => return (.object,label,.direct,t)
    | "dum" => return (.constructedObject,label,.direct,t)
    | _ => none
  | _ => none

def assertion (ts : Tokens) : Option (Query × Tokens) := do
  let (owner,label,ch,t) ← access (← take [.dot,.word "sameValue",.lp] ts)
  let ⟨.str s,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::t ← take [.dot,.word "name",.comma] t | none
  return (⟨owner,label,ch,s⟩,t)

def checks : Nat → Tokens → Option (List Query × Tokens)
  | n+1,⟨.word "assert",_⟩::ts => do
    let (q,t) ← assertion ts
    let (qs,t) ← checks n t
    return (q::qs,t)
  | _,ts => some ([],ts)

end JsProof.Test262.FunctionComputedName
