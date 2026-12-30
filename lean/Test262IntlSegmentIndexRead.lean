import Test262IntlSegmentIndexLayout

/-!
The two closed index lists are read from their executable expression
descriptions. Contiguous 0n and 1n are distinct from numeric literals.
No newline can intervene after return or before the assertion arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentIndex
open Values


open PromiseMethod (take sameLine)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens

structure Program where
  input : Text
  mode : Mode
  deriving Repr, Lean.ToExpr

namespace Read

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'0'::'n'::rest => do return ⟨.word "#0n",line⟩ :: (← scan n false rest)
  | n+1,line,'1'::'n'::rest => do return ⟨.word "#1n",line⟩ :: (← scan n false rest)
  | n+1,line,c::cs => do
    let (part,tail) ← PromiseMethod.extra line c cs
    let ts ← scan n part.after tail
    return part.emit line ts

def magnitude : Int → List Lexeme
  | .ofNat n => [.number n]
  | .negSucc n => [.minus,.number (n+1)]

def len : List Lexeme := [.word "input",.dot,.word "length"]

def method (name body : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← take ([.lc] ++ name ++ [.lp,.rp,.lc,.word "return"]) ts
  guard (sameLine t)
  take (body ++ [.semi,.rc,.rc]) t

def index : Index → Tokens → Option Tokens
  | .symbol => take [.word "Symbol",.lp,.rp]
  | .literal 0 => take [.word "#0n"]
  | .literal 1 => take [.word "#1n"]
  | .literal (-1) => take [.minus,.word "#1n"]
  | .literal _ => fun _ => none
  | .big n => take ([.word "BigInt",.lp] ++ magnitude n ++ [.rp])
  | .bigLength => take ([.word "BigInt",.lp] ++ len ++ [.rp])
  | .length => take len
  | .nextTenth => take (len ++ [.plus,.tenths 0 1])
  | .integer n => take (magnitude n)
  | .string s => take [.str s]
  | .positiveInfinity => take [.word "Infinity"]
  | .negativeInfinity => take [.minus,.word "Infinity"]
  | .ordinaryString => method [.word "toString"] [.str (text "-1")]
  | .ordinaryNumber => method [.word "valueOf"] len
  | .exotic => method [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] [.minus,.number 1]

def indices : List Index → Tokens → Option Tokens
  | [],t => take [.rb,.semi] t
  | x::xs,t => do indices xs (← take [.comma] (← index x t))

def body (m : Mode) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "granularities",.dot,.word "forEach",.lp,.word "function",.lp,
    .word "granularity",.rp,.lc,.word "const",.word "segmenter",.eq,.word "new",.word "Intl",.dot,
    .word "Segmenter",.lp,.word "undefined",.comma,.lc,.word "granularity",.rc,.rp,.semi,
    .word "const",.word "segment",.eq,.word "segmenter",.dot,.word "segment",.lp,
    .word "input",.rp,.semi,.word m.name,.dot,.word "forEach",.lp,.word "function",.lp,
    .word "index",.rp,.lc] ts
  let call : List Lexeme := [.word "segment",.dot,.word "containing",.lp,.word "index",.rp,.semi]
  match m with
  | .throws =>
    let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
      .comma,.lp,.rp] t | none
    take ([.lc] ++ call ++ [.rc,.rp]) t
  | .outside =>
    take ([.word "const",.word "result",.eq] ++ call ++ [.word "assert",.dot,.word "sameValue",
      .lp,.word "undefined",.comma,.word "result",.rp,.semi]) t

end Read

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Intl segment index token"

def parse (ts : Tokens) : Option Program := do
  let ⟨.str input,_⟩::t ← take [.word "const",.word "input",.eq] ts | none
  let ⟨.word name,_⟩::t ← take [.semi,.word "const",.word "granularities",.eq,.lb,
    .word "undefined",.comma,.str (text "grapheme"),.comma,.str (text "word"),.comma,
    .str (text "sentence"),.rb,.semi,.word "const"] t | none
  let mode ← if name = Mode.throws.name then some Mode.throws else
    if name = Mode.outside.name then some Mode.outside else none
  let t ← Read.indices mode.source (← take [.eq,.lb] t)
  let [] ← take [.rc,.rp,.semi,.rc,.rp,.semi] (← Read.body mode t) | none
  return ⟨input,mode⟩

end JsProof.Test262.IntlSegmentIndex
