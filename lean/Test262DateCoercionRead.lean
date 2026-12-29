import Test262DateCoercionRun
import Test262DateUtcRead

/-! Only unshadowed bindings and a closed zero-parameter function.
A return line break is rejected even inside a block comment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateCoercion
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateUtc.lexAll

def reserved := ["Date","Symbol","Object","assert","TypeError","RangeError","Test262Error",
  "arguments","eval","undefined","Infinity","NaN"]

def binding (seen : List String) : Reader String := fun t => do
  let (name,t) ← localName (← take [.word "var"] t)
  guard (!seen.contains name)
  return (name,t)

def target (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← binding reserved ts
  return (x,← take [.eq,.lc,.rc,.semi] t)

def method (x : String) (t : Tokens) :=
  take [.word x,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.eq,
    .word "function",.lp,.rp,.lc] t

def input : Reader Input
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.nil,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "toPrimitive",_⟩::t => some (.symbol,t)
  | t => do
    let (n,t) ← DateUtc.numeric t
    return (.number n,t)

def call (x : String) (t : Tokens) := take [.word "new",.word "Date",.lp,.word x,.rp] t

def expected (x : String) : Reader DateArgument.Expect := fun ts => do
  if let some t := same ts then
    let (m,t) ← word (← take [.dot] (← call x t))
    guard (m == "getTime" || m == "valueOf")
    let (n,t) ← DateUtc.numeric (← take [.lp,.rp,.comma] t)
    return (.read (m == "valueOf") n,← endAssert t)
  let (error,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (error == "TypeError" || error == "RangeError")
  let t ← call x (← take [.comma,.word "function",.lp,.rp,.lc] t)
  return (.error (error == "TypeError"),← endAssert (← take [.semi,.rc] t))

def returning (x : String) (t : Tokens) := do
  let t ← take [.word "return"] (← method x t)
  let ⟨_,false⟩::_ := t | none
  return t

def header (x y : String) (t : Tokens) := do
  take [.word y,.semi,.rc,.semi] (← returning x t)

def repeated (x y : String) : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | k+1,t => do
    let (a,t) ← input (← take [.word y,.eq] t)
    let (e,t) ← expected x (← take [.semi] t)
    return ⟨a,e⟩::(← repeated x y k t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← target ts
  if let some (y,u) := binding (x::reserved) t then
    let rest ← header x y (← take [.semi] u)
    guard (!rest.isEmpty)
    repeated x y 9 rest
  else
    let (a,t) ← input (← returning x t)
    let (e,[]) ← expected x (← take [.semi,.rc,.semi] t) | none
    return [⟨a,e⟩]

end JsProof.Test262.DateCoercion
