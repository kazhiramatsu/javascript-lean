import Test262FunctionSpreadPrimitiveLoop
import Test262SmGeneratorSyntaxChunks
import Test262PrototypeGuardsTerms

/-! Only contiguous three dots begin spread. The arrow and return tokens retain their line-terminator restrictions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionSpreadPrimitive
open Objects
open Values (Datum Text)


open Iteration
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '\n' then some (.space true,cs) else
  match c,cs with
  | '.','.'::'.'::tail => some (.symbol (.word "..."),tail)
  | _,_ => Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
def lexAll := SmScanner.lex scheme

def safe : Tokens → Bool
  | ⟨.arrow,true⟩::_ => false
  | _::ts => safe ts
  | [] => true

def atom : Reader Atom
  | .word "Symbol"::.dot::.word "iterator"::tail => some (.symbol,tail)
  | ts => do
    let (v,t) ← BoundInvocation.scalar ts
    return (.scalar v,t)

def array : Nat → Reader (List Atom)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← atom ts
    if let .comma::r := t then
      let (xs,r) ← array n r
      return (x::xs,r)
    return ([x],← consume [.rb,.semi] t)

structure Program where
  items : List Atom
  typeError : Bool
  deriving Lean.ToExpr

def decode (ts : Input) : Option Program := do
  let (xs,t) ← array 16 (← consume [.word "let",.word "primitives",.eq,.lb] ts)
  let t ← consume [.word "function",.word "f",.lp,.rp,.lc,.rc,
    .word "for",.lp,.word "let",.word "primitive",.word "of",.word "primitives",.rp,.lc] t
  let .word kind::rest ← consume [.word "let",.word "arg",.eq,.lc,.lb,
    .word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,.word "return",.word "primitive",
    .semi,.rc,.rc,.semi,.word "assert",.dot,.word "throws",.lp] t | none
  guard (kind == "TypeError" || kind == "RangeError")
  let [] ← consume [.comma,.lp,.rp,.arrow,.word "f",.lp,.word "...",.word "arg",.rp,.rp,.semi,.rc]
    rest | none
  return ⟨xs,kind == "TypeError"⟩

def parse (ts : Tokens) : Option Program := do
  guard (safe ts && BoundInvocation.safeReturn ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.FunctionSpreadPrimitive
