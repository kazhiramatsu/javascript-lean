import Test262HarnessArrayRun

/-!
Lex the additional operators as contiguous tokens. The diagnostic
template is the single fixed template in the helper. Its substitution
is an arrow function with the ordinary Function.prototype.toString.
An elision consumes a slot. A trailing comma following a value does not.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def literalChars : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | _::_,[] => none
  | c::cs,d::ds => if c = d then literalChars cs ds else none

def caughtTemplate := bytes "Expected ${func} to throw, but it didn't.`"

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'!'::'='::'='::cs => do
    return ⟨.word "#neq",line⟩ :: (← scan n false cs)
  | n+1,line,'.'::'.'::'.'::cs => do
    return ⟨.word "#spread",line⟩ :: (← scan n false cs)
  | n+1,line,'1'::'n'::cs => do
    guard (!cs.head?.any idPart)
    return ⟨.word "#oneBig",line⟩ :: (← scan n false cs)
  | n+1,line,'`'::cs => do
    let tail ← literalChars caughtTemplate cs
    return ⟨.word "#caughtMessage",line⟩ :: (← scan n false tail)
  | n+1,line,c::cs => do
    let (part,tail) ← JsProof.Test262.Runtime.Lex.read false line c cs
    let ts ← scan n part.after tail
    return part.emit line ts

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs
    | reject "syntax" "unsupported array assertion token"
  return ts

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def parseItem : Reader Item
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::ts => some (.symbol none,ts)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.str t,_⟩::⟨.rp,_⟩::ts => some (.symbol (some t),ts)
  | ⟨.word "obj",_⟩::ts => some (.shared,ts)
  | ⟨.str text,_⟩::ts => some (.data (.text text),ts)
  | ts => do
    let (.lit v,ts) ← HarnessSelf.atom ts | none
    return (.data v,ts)

def array : Nat → Reader (List (Option Item))
  | 0,_ => none
  | _+1,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,⟨.comma,_⟩::ts => do
    let (tail,ts) ← array n ts
    return (none::tail,ts)
  | n+1,ts => do
    let (v,ts) ← parseItem ts
    if let some ts := take [.rb] ts then return ([some v],ts)
    let (tail,ts) ← array n (← take [.comma] ts)
    return (some v::tail,ts)

def arrayLikeRead (ts : Tokens) : Option (Operand × Tokens) := do
  let ts ← take [.lc,.word "length",.colon,.number 3,.comma,.number 0,.colon] ts
  let (a,ts) ← parseItem ts
  let (b,ts) ← parseItem (← take [.comma,.number 1,.colon] ts)
  let (c,ts) ← parseItem (← take [.comma,.number 2,.colon] ts)
  return (.ordinary [a,b,c],← take [.rc] ts)

def operand : Reader Operand
  | ⟨.lb,_⟩::ts => do
    let (vs,ts) ← array 32 ts
    return (.array vs,ts)
  | ⟨.word "undefined",_⟩::ts => some (.missing,ts)
  | ⟨.word "null",_⟩::ts => some (.nil,ts)
  | ⟨.word "first",_⟩::ts => some (.binding .first,ts)
  | ⟨.word "second",_⟩::ts => some (.binding .second,ts)
  | ⟨.word "arguments",_⟩::ts => some (.binding .args,ts)
  | ⟨.word "fixture",_⟩::ts => some (.binding .fixture,ts)
  | _ => none

theorem adjacentBigInt :
    scan 4 true ['1','n',')'] = some [⟨.word "#oneBig",true⟩,⟨.rp,false⟩] ∧
    scan 4 true ['1','n','a'] = none := ⟨rfl,rfl⟩

end JsProof.Test262.HarnessArray
