import Test262GeneratorMethodBody

/-!
Read generator declarations, expressions and methods independently
of the calling expressions. A method must be selected through its
original object or prototype. Newline ASI after an initializer is
restricted to a subsequent simple identifier assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

namespace Read

def members (home : Home) : Nat → Reader (List Definition)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (x,tail) ← genName (← take [.star] ts)
    let (c,tail) ← code tail
    let tail ← match home with
      | .binding => none
      | .object _ =>
        if tail.head?.any (fun t => t.kind == .rc) then some tail
        else take [.comma] tail
      | .prototype _ => some tail
    let (rest,tail) ← members home n tail
    return (⟨⟨home,x⟩,c⟩::rest,tail)

def group (holder : String) (home : Home) (ts : Tokens) : Option (Command × Tokens) := do
  let (methods,tail) ← members home 8 (← take [.lc] ts)
  guard (!methods.isEmpty && distinct (methods.map fun m => m.path.name))
  return (.define holder methods,tail)

def afterObject (ts : Tokens) : Option Tokens := do
  if let some tail := endStmt ts then return tail
  let ⟨.word x,true⟩::⟨.eq,_⟩::_ := ts | none
  guard (Realm.scriptIdentifier x)
  return ts

def definition (ts : Tokens) : Option (Command × Tokens) := do
  if let some rest := take [.word "class"] ts then
    let (x,rest) ← name rest
    return ← group x (.prototype x) rest
  if let some tail := take [.word "function",.star] ts then
    let (x,tail) ← genName tail
    let (c,tail) ← code tail
    return (.define x [⟨⟨.binding,x⟩,c⟩],tail)
  let (x,ts) ← name (← take [.word "var"] ts)
  let ts ← take [.eq] ts
  if let some tail := take [.word "function",.star] ts then
    let (c,tail) ← code tail
    return (.define x [⟨⟨.binding,x⟩,c⟩],← afterObject tail)
  let (defn,tail) ← group x (.object x) ts
  return (defn,← afterObject tail)

def input (ts : Tokens) : Option (Input × Tokens) := do
  if let some (v,tail) := scalar ts then return (.value v,tail)
  let (x,tail) ← name ts
  return (.name x,tail)

def inputs : Nat → Reader (List Input)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← input ts
    if let some rest := take [.comma] ts then
      let (xs,tail) ← inputs n rest
      return (x::xs,tail)
    return ([x],ts)

def path (ts : Tokens) : Option (Path × Tokens) := do
  let (x,tail) ← genName ts
  if let some rest := take [.dot,.word "prototype",.dot] tail then
    let (key,rest) ← genName rest
    return (⟨.prototype x,key⟩,rest)
  if let some rest := take [.dot] tail then
    let (key,rest) ← genName rest
    return (⟨.object x,key⟩,rest)
  return (⟨.binding,x⟩,tail)

def call (ts : Tokens) : Option (Call × Tokens) := do
  let (target,ts) ← path ts
  let ts ← take [.lp] ts
  let (args,tail) := (inputs 8 ts).getD ([],ts)
  return (⟨target,args⟩,← take [.rp] tail)

def nextTail (recv : Origin) (ts : Tokens) : Option (Next × Tokens) := do
  let ts ← take [.dot,.word "next",.lp] ts
  let (arg,tail) := (input ts).getD (.value .undef,ts)
  return (⟨recv,arg⟩,← take [.rp] tail)

def request (ts : Tokens) : Option (Next × Tokens) := do
  if let some (c,tail) := call ts then
    if let some result := nextTail (.direct c) tail then return result
  let (x,tail) ← name ts
  return ← nextTail (.variable x) tail

def rhs (ts : Tokens) : Option (Initial × Tokens) := do
  if let some rest := take [.lc,.rc] ts then return (.object,rest)
  if let some (v,tail) := scalar ts then return (.constant v,tail)
  if let some (n,tail) := request ts then return (.resume n,tail)
  let (c,tail) ← call ts
  return (.start c,tail)

def binding (ts : Tokens) : Option (Command × Tokens) := do
  let mark := take [.word "var"] ts
  let ts := mark.getD ts
  if mark.isSome then
    let (xs,tail) ← names 8 ts
    if let some endVar := endStmt tail then return (.reserve xs,endVar)
  let (x,ts) ← name ts
  let (e,ts) ← rhs (← take [.eq] ts)
  return (.set mark.isSome x e,← endStmt ts)

end Read
end JsProof.Test262.GeneratorMethod
