import ObjectIntlOptions
import Test262IntlDateFractionSyntax

/-!
The omitted-argument table keeps its complete UTF-16 input. The grid productions fix both explicit receiver/argument lists, both indexed reads and the complete diagnostic. Respect the return and postfix line restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompare
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (take immediate Reader)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme

inductive Program where
  | missing (ss : List Text)
  | grid (left : Bool)
  deriving Lean.ToExpr,Repr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'<'::cs => do return ⟨.word "<",line⟩::(← scan n false cs)
  | n+1,line,'?'::cs => do return ⟨.word "?",line⟩::(← scan n false cs)
  | n+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space l => scan n l t
    | .symbol x => return ⟨x,line⟩::(← scan n false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported localeCompare token"

def q (s : String) := Runtime.Lexeme.str (ascii s)
def same : Words := [.word "assert",.dot,.word "sameValue",.lp]
def startLoop (key i : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word i,.semi,.word "for",.lp,.word i,.eq,.number 0,.semi,.word i,
    .word "<",.word key,.dot,.word "length",.semi,.word i] ts
  immediate [.increment,.rp,.lc] t

def init (name : String) : Words := [.word "var",.word name,.eq,.lb]
def items : Nat → Reader (List Text)
  | n+1,⟨.str x,_⟩::⟨.comma,_⟩::ts => do
    let (xs,t) ← items n ts
    return (x::xs,t)
  | _,⟨.str x,_⟩::⟨.rb,_⟩::⟨.semi,_⟩::ts => some ([x],ts)
  | _,_ => none

def direct (v : Words) : Words := [.word "thisValue",.dot,.word "localeCompare",.lp] ++ v ++ [.rp]
def equal (x y : Words) (msg : String) :=
  same ++ direct x ++ [.comma] ++ direct y ++ [.comma,q msg,.rp,.semi]

def missing (ts : Tokens) : Option Program := do
  let (ss,t) ← items ts.length (← take (init "thisValues") ts)
  let t ← startLoop "thisValues" "i" t
  let t ← take [.word "var",.word "thisValue",.eq,.word "thisValues",.lb,.word "i",.rb,.semi] t
  let t ← take (equal [] [.word "undefined"]
    "String.prototype.localeCompare does not treat missing 'that' argument as undefined.") t
  let [.mk .rc _] ← take (equal [.word "undefined"] [q "undefined"]
    "String.prototype.localeCompare does not treat undefined 'that' argument as \"undefined\".") t | none
  return .missing ss

def declaration (lit : Bool) (key : String) (ts : Tokens) : Option Tokens := do
  let t ← take (init key) ts
  if lit then
    take [q "true",.comma,q "5",.comma,q "hello",.comma,q "good bye",.rb,.semi] t
  else
    let t ← take [.word "true",.comma,.number 5,.comma,q "hello",.comma,.lc,.word "toString",
      .colon,.word "function",.lp,.rp,.lc,.word "return"] t
    immediate [q "good bye",.semi,.rc,.rc,.rb,.semi] t

def x : Words := [.word "thisValues",.lb,.word "i",.rb]
def y : Words := [.word "thatValues",.lb,.word "j",.rb]
def target : Words := [.word "var",.word "result",.eq,.word "String",.dot,.word "prototype",.dot,
  .word "localeCompare",.dot,.word "call",.lp] ++ x ++ [.comma] ++ y ++ [.rp,.semi]

def assertion := same ++ [.lp,.word "result",.same,.number 0,.rp,.comma,.lp,.word "i",.same,
  .word "j",.rp,.comma,q "localeCompare treats ",.plus] ++ x ++ [.plus,q " and ",.plus] ++ y ++
  [.plus,q " as ",.plus,.lp,.word "result",.same,.number 0,.word "?",q "equal",.colon,
    q "different",.rp,.plus,q ".",.rp,.semi]

def grid (left : Bool) (ts : Tokens) : Option Program := do
  let t ← declaration left "thisValues" ts
  let t ← declaration (!left) "thatValues" t
  let t ← startLoop "thisValues" "i" t
  let t ← startLoop "thatValues" "j" t
  let [] ← take (target ++ assertion ++ [.rc,.rc]) t | none
  return .grid left

def parse (ts : Tokens) := missing ts <|> grid false ts <|> grid true ts
end JsProof.Test262.IntlCompare
