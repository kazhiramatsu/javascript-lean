import Test262JSONBigIntRun

/-! The raw spelling of a strict directive matters. Mark only the two
unescaped spellings. Other strings use the ordinary cooked lexer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONBigInt
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open BigIntMethod (Origin)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,x::'u'::'s'::'e'::' '::'s'::'t'::'r'::'i'::'c'::'t'::y::cs => do
    guard ((x.toNat == 34 || x.toNat == 39) && x == y)
    return ⟨.word "#directive",line⟩ :: (← scan fuel false cs)
  | fuel+1,line,c::cs => do
    if digit c then
      let (xs,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line xs (← scan fuel false rest)
    let (p,rest) ← NumberRange.piece line c cs
    return p.emit line (← scan fuel p.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "jsonBigInt" "unsupported JSON BigInt token"

def tokens (ts : Tokens) : Option Input := do
  guard (ts.all fun t => !(t.line &&
    (decide (t.lexeme = .arrow) || decide (t.lexeme = .increment))))
  JSONReviver.separated ts

def remote : Reader String
  | .word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    let ts ← consume [.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global",.semi] ts
    return (name,ts)
  | _ => none

def whereFrom (other : Option String) : Input → Origin × Input
  | .word name :: .dot :: rest =>
    if other = some name then (.foreign,rest) else (.current,.word name :: .dot :: rest)
  | ts => (.current,ts)

def literal : Reader Int
  | .word "#big" :: .number n :: rest => some (n,rest)
  | .minus :: .word "#big" :: .number n :: rest => some (-(n : Int),rest)
  | _ => none

def operand (other : Option String) (ts : Input) : Option (Amount × Input) := do
  if let some (value,rest) := literal ts then return (.bigint value,rest)
  let (_,ts) := whereFrom other ts
  let .word "BigInt" :: .lp :: .number n :: .rp :: rest := ts | none
  return (.cast n,rest)

def expression (other : Option String) (env : List String) (ts : Input) :
    Option (Expr × Input) := do
  if let some (amount,tail) := operand other ts then return (.plain amount,tail)
  let (origin,more) := whereFrom other ts
  if let .word "Object" :: .lp :: rest := more then
    let (value,.rp :: ts) ← operand other rest | none
    return (.wrapped origin value,ts)
  let .word name :: rest := ts | none
  guard (env.contains name)
  return (.ref name,rest)

def headOf (other : Option String) (ts : Input) : Option (Origin × Input) := do
  let (origin,ts) := whereFrom other ts
  let ts ← consume [.word "BigInt",.dot,.word "prototype"] ts
  return (origin,ts)

def getterStatement (other : Option String) (ts : Input) : Option (Statement × Input) := do
  let ts ← consume [.word "Object",.dot,.word "defineProperty",.lp] ts
  let (origin,ts) ← headOf other ts
  let ts ← consume [.comma,.str Objects.JSONWrite.field,.comma,.lc,.word "get",.lp,.rp,.lc,
    .word "#directive",.semi,.word "return",.lp,.rp,.arrow,.word "typeof",.word "this",.semi,
    .rc,.rc,.rp,.semi] ts
  return (.define origin .strictGetter,ts)

def assignmentHead (other : Option String) (ts : Input) : Option (Origin × Input) := do
  let (origin,ts) ← headOf other ts
  let ts ← consume [.dot,.word "toJSON",.eq,.word "function",.lp,.rp,.lc] ts
  return (origin,ts)

def methodStatement (other : Option String) (ts : Input) : Option (Statement × Input) := do
  let (origin,ts) ← assignmentHead other ts
  let ts ← consume [.word "return",.word "this",.dot,.word "toString",.lp,.rp,.semi,.rc,.semi] ts
  return (.define origin .display,ts)

end JsProof.Test262.JSONBigInt
