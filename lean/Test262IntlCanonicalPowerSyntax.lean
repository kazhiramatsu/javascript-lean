import Test262IntlCanonicalSyntax

/-!
Only the extra greater-than token extends the shared lexer. Numeric
tenths and ++ use its ordinary contiguous-token handling. Keep all
line terminators relevant to return, throw and postfix increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalPower
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message)
open IntlCanonical.Read (callee array)
open IntlConstruction.Read (ascii)

abbrev Tokens := Runtime.Tokens
structure Program where
  tag : Text
  spare : Text
  expected : Text
  deriving Repr, Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'>'::t => do return ⟨.word ">",line⟩::(← scan n false t)
  | n+1,line,c::t => do
    let (x,t) ← PromiseMethod.extra line c t
    return x.emit line (← scan n x.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large locale request"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
    | none => reject "syntax" "unsupported locale length token"
    | some t => .ok t

namespace Read
def binding : List Lexeme := [.word "var",.word "locales",.eq]
def locale := binding ++ [.lc,.str (ascii "0"),.colon]
def second : List Lexeme := [.comma,.str (ascii "1"),.colon]
def getter (name : String) : List Lexeme := [.word "Object",.dot,.word "defineProperty",.lp,
  .word "locales",.comma,.str (ascii name),.comma,.lc,.word "get",.colon,.word "function",
  .lp,.rp,.lc]
def declare : List Lexeme := [.comma,.rc,.semi] ++ getter "length"
def finish : List Lexeme := [.rc,.rc,.rp,.semi]
def invoke : List Lexeme := callee ++ [.lp,.word "locales",.rp]

def sameLine (ts : Tokens) (xs : List Lexeme) : Option Tokens := do
  let ⟨_,false⟩::_ := ts | none
  take xs ts

def body (ts : Tokens) (v : List Lexeme) : Option Tokens := do
  sameLine (← take (declare ++ [.word "return"]) ts) (v ++ finish)

def raises (ts : Tokens) (error : String) : Option Tokens := do
  message (← take ([.word "assert",.dot,.word "throws",.lp,.word error,.comma,
    .word "function",.lp,.rp,.lc] ++ invoke ++ [.semi,.rc]) ts)

def compare (ts : Tokens) : Option (List Text × Tokens) := do
  let (xs,t) ← array (← take (IntlCanonical.Read.compare ++ invoke ++ [.comma]) ts)
  return (xs,← message t)

def getterRows (ts : Tokens) : Option (Program × Tokens) := do
  let ⟨.str a,_⟩::t ← take locale ts | none
  let t ← sameLine (← take (declare ++ [.word "throw"]) t)
    ([.word "new",.word "Test262Error",.lp,.rp] ++ finish)
  let t ← raises t "Test262Error"
  let ⟨.str b,_⟩::t ← take (locale ++ [.str a] ++ second) t | none
  let ([x],t) ← compare (← body t [.str (ascii "1")]) | none
  let row := locale ++ [.str a] ++ second ++ [.str b]
  let ([y],t) ← compare (← body (← take row t) [.tenths 1 3]) | none
  guard (x = y)
  let t ← body (← take row t) [.word "Symbol",.lp,.str (ascii "1.8"),.rp]
  let t ← raises t "TypeError"
  let ([],t) ← compare (← body (← take row t) [.minus,.word "Infinity"]) | none
  return (⟨a,b,x⟩,t)
end Read
end JsProof.Test262.IntlCanonicalPower
