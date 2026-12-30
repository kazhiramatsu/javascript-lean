import Test262IntlDigitCoercionSyntax

/-!
Accessor receiver and body identifiers are fixed. A line break between return and the operand invalidates the parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitCoercion
open Values Objects


open Objects.Intl.Digits.Operand
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
open IntlConstruction.Read (assertion)
namespace Read

def getter (k : String) (v : Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨a,false⟩::t ← take [.word "get",.word k,.lp,.rp,.lc,
    .word "callOrder",.dot,.word "push",.lp,.str (ascii k),.rp,.semi,.word "return"] ts | none
  guard (a = v)
  take [.semi,.rc] t

def make : List Lexeme :=
  [.rc,.rp,.semi,.word "const",.word "resolvedOptions",.eq,.word "nf",.dot,
    .word "resolvedOptions",.lp,.rp,.semi,.word "assert",.lp]
def has (m : Mode) : List Lexeme :=
  [.str (ascii m.last),.word "in",.word "resolvedOptions",.comma,
   .str (ascii "has property for value "),.plus,.word "value",.rp,.semi]
def observed (m : Mode) : List Lexeme :=
  [.word "resolvedOptions",.dot,.word m.last,.comma,.word "expected",.rp,.semi,
    .word "assert",.dot,.word "compareArray",.lp]
def calls (m : Mode) : List Lexeme :=
  [.word "callOrder",.comma,.lb,.str (ascii m.first),.comma,.str (ascii m.last),.rb,.rp,.semi,.rc]
def pattern : List Lexeme :=
  [.semi,.word "for",.lp,.word "const",.lb,.word "value",.comma,.word "expected",
    .rb,.word "of",.word "values",.rp,.lc]
def localArray : List Lexeme :=
  [.word "const",.word "callOrder",.eq,.lb,.rb,.semi,.word "const",.word "nf",.eq]
def create : List Lexeme :=
  [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.lb,.rb,.comma,.lc]
def mode : Tokens → Option Mode
  | ⟨.word "get",_⟩::⟨.word k,_⟩::_ =>
    if k = Mode.increment.first then some Mode.increment else some Mode.trailing
  | _ => none

def body (m : Mode) (ts : Tokens) : Option Tokens := do
  let t ← getter m.first (if m = .increment then .str (ascii "standard") else .number 1) ts
  let t ← getter m.last (.word "value") (← take [.comma] t)
  let t ← if m = .increment then take [.comma,.word "minimumFractionDigits",.colon,.number 3] t
    else pure t
  take (make ++ has m ++ assertion ++ observed m ++ calls m) t
end Read

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← Read.rows 66 [] (← take [.word "const",.word "values",.eq,.lb] ts)
  guard (!xs.isEmpty)
  let t ← take (Read.pattern ++ Read.localArray ++ Read.create) t
  let m ← Read.mode t
  let [] ← Read.body m t | none
  return ⟨m,xs⟩
end JsProof.Test262.IntlDigitCoercion
