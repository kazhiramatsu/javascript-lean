import Test262StackAccessObserve
import Test262GlobalPrimitiveRead

/-!
Error stack accessors. Read the complete var binding, optional isConstructor helper, receiver loop with two availability branches, or direct and ordinary prototype writes with descriptor checks. Primitive label strings and assertion messages are not evaluated as code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackAccess
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorIdentity (Target seed place isError Branded)
open JsProof.Objects.Iteration
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)

def read (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c with
  | '<' => some (.symbol (.word "<"),cs)
  | '?' => some (.symbol (.word "?"),cs)
  | _ => GlobalPrimitive.read line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← read line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match scan (input.length+1) false input with
  | none => reject "stack-access" "unsupported token"
  | some ts => .ok ts

def proto : List Lexeme := [.word "Error",.dot,.word "prototype"]
def descriptor : List Lexeme := [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ++
    proto ++ [.comma,.str (ascii "stack"),.rp]
def bind (r : Role) (name : String) :=
  take ([.word "var",.word name,.eq] ++ descriptor ++ [.dot,.word r.word,.semi])
def accessorHead (r : Role) := bind r r.word
def same := GlobalPrimitive.start
def throws : List Lexeme := [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]
def caught : List Lexeme := [.semi,.rc]

def tagged (r : Role) (ts : Tokens) : Option (Text × Tokens) := do
  let (tag,t) ← string (← same [.word "typeof",.word r.word] ts)
  return (tag,← take [.rp,.semi] t)

def ctor (r : Role) (ts : Tokens) : Option Program := do
  let (b,t) ← boolean (← same [.word "isConstructor",.lp,.word r.word,.rp] ts)
  let args := if r = .set then [Lexeme.str []] else []
  let [] ← take (throws ++ [.word "new",.word r.word,.lp] ++ args ++
    [.rp,.semi,.rc,.rp,.semi]) (← message t) | none
  return .ctor r b

def row (payload : List Lexeme) (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← take [.lb] ts)
  take ([.comma] ++ payload ++ [.rb]) t

def feature (name : String) : List Lexeme :=
  [.word "typeof",.word name,.same,.str (ascii "undefined"),.word "?",.word "null",.colon]

def entries (ts : Tokens) : Option (Text × Tokens) := do
  let u ← row [.word "undefined"] (← take [.word "var",.word "badReceivers",.eq,.lb] ts)
  let n ← row [.word "null"] (← take [.comma] u)
  let t ← row [.word "true"] (← take [.comma] n)
  let f ← row [.word "false"] (← take [.comma] t)
  let i ← row [.number 1] (← take [.comma] f)
  let (_,j) ← string (← take [.comma,.lb] i)
  let (s,k) ← string (← take [.comma] j)
  let a ← row [.word "Symbol",.lp,.str (ascii "s"),.rp]
    (← take ([.rb,.comma] ++ feature "Symbol") k)
  let b ← row [.word "BigInt",.lp,.number 0,.rp] (← take ([.comma] ++ feature "BigInt") a)
  return (s,← take [.rb,.semi] b)

def loopHead : List Lexeme := [.word "for",.lp,.word "var",.word "i",.eq,.number 0,
  .semi,.word "i",.word "<",.word "badReceivers",.dot,.word "length",.semi,.increment,
  .word "i",.rp,.lc,.word "if",.lp,.bang,.word "badReceivers",.lb,.word "i",.rb,.rp,
  .word "continue",.semi]

def readPair (name : String) (j : Nat) : List Lexeme :=
  [.word "var",.word name,.eq,.word "badReceivers",.lb,.word "i",.rb,.lb,.number j,.rb,.semi]

def callHead (r : Role) := throws ++ [.word r.word,.dot,.word "call",.lp]

def extraCalls (ts : Tokens) : Option Tokens := do
  let k ← message (← take (callHead .set ++ [.word "undefined",.comma,.number 0,.rp] ++ caught) ts)
  message (← take (callHead .set ++ [.word "null",.comma,.lc,.rc,.rp] ++ caught) k)

def bad (r : Role) (ts : Tokens) : Option Program := do
  let (tag,t) ← tagged r ts
  let (s,u) ← entries t
  let j ← take (loopHead ++ readPair "label" 0 ++ readPair "value" 1 ++ callHead r ++ [.word "value"]) u
  let (v,k) ← if r = .get then pure ([],j) else string (← take [.comma] j)
  let l ← take ([.rp] ++ caught ++ [.comma,.word "label",.rp,.semi,.rc]) k
  let [] ← if r = .get then pure l else extraCalls l | none
  return .bad r tag s v

def descTag (r : Role) (ts : Tokens) : Option (Text × Tokens) := do
  let (tag,t) ← string (← same [.word "typeof",.word "desc",.dot,.word r.word] ts)
  return (tag,← message t)

def absent (field : String) (ts : Tokens) : Option Tokens := do
  message (← take [.word "undefined"] (← same [.word "desc",.dot,.word field] ts))

def protectedRead (ts : Tokens) : Option Program := do
  let (s,t) ← string (← take (callHead .set ++ proto ++ [.comma]) ts)
  let u ← message (← take ([.rp] ++ caught) t)
  let (v,k) ← string (← take (throws ++ proto ++ [.dot,.word "stack",.eq]) u)
  let l ← message (← take caught k)
  let z ← message (← take ([.word "var",.word "desc",.eq] ++ descriptor ++ [.semi,.word "assert",
    .dot,.word "notSameValue",.lp,.word "desc",.comma,.word "undefined"]) l)
  let (g,a) ← descTag .get z
  let (p,b) ← descTag .set a
  let [] ← absent "writable" (← absent "value" b) | none
  return .guardHome s v g p

def parse (ts : Tokens) : Option Program := do
  match accessorHead .get ts with
  | some t => ctor .get t <|> bad .get t
  | none =>
    let t ← accessorHead .set ts
    ctor .set t <|> bad .set t <|> protectedRead t

end JsProof.Test262.StackAccess
