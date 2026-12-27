import Test262StringSubstrLoop
import Test262StringSubstrScan
import Test262BigIntMethodRead

/-! Read the two reference functions by role. Every occurrence after a
binding must name the checked parameter or local, including both sides
of a range assertion. The helpers have disjoint local scopes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSubstrReference.Parser
open TypedArrayBrands (Reader Tokens)

def same : Lex.Kind → Lex.Kind → Bool
  | .word x,.word y => decide (x = y)
  | .decimal n,.decimal m => n == m
  | .fraction n e,.fraction m f => n == m && decide (e = f)
  | .text x,.text y => x == y
  | .sign x,.sign y => x == y
  | .equal true false,.equal true false
  | .logical .coalesce,.logical .coalesce | .logical .andOp,.logical .andOp
  | .lp,.lp | .rp,.rp | .lb,.lb | .rb,.rb | .lc,.lc | .rc,.rc
  | .gt,.gt | .question,.question | .dot,.dot | .comma,.comma | .colon,.colon
  | .semi,.semi => true
  | _,_ => false

def eat : Tokens → Tokens → Option Tokens
  | [],rest => some rest
  | k :: ks,s :: ss => if same k s then eat ks ss else none
  | _,_ => none

def fresh (used : List String) (x : String) : Bool :=
  Realm.scriptIdentifier x && !used.contains x

def binding (used : List String) : Reader String
  | .word "let" :: .word name :: .gt :: ts => do
    guard (fresh used name)
    return (name,ts)
  | _ => none

def assertion : Tokens := [.word "assert",.dot,.word "sameValue",.lp]

def typeofCheck (x t : String) : Tokens := assertion ++
  [.word "typeof",.word x,.comma,.text ((bytes t).map Char.toNat),.rp,.semi]

def integerHelper : Reader String
  | .word "function" :: .word fn :: .lp :: .word x :: .rp :: .lc :: ts => do
    guard (fresh [] fn && fresh [fn] x)
    let ts ← eat (typeofCheck x "number") ts
    let rest ← eat [.word "return",.word "Number",.dot,.word "isNaN",.lp,.word x,.rp,
      .word "?",.decimal 0,.colon,.word "Math",.dot,.word "trunc",.lp,.word x,.rp,
      .semi,.rc] ts
    return (fn,rest)
  | _ => none

def bounds (low : Lex.Kind) (v size : String) : Tokens :=
  [.word "assert",.lp,low,.word "<=",.word v,.logical .andOp,.word v,.word "<=",
    .word size,.rp,.semi]

def clampStart (used : List String) (int start size : String) (ts : Tokens) :
    Option (String × Tokens) := do
  let (a,ts) ← binding used ts
  let ts ← eat [.word int,.lp,.word start,.rp,.semi,
    .word "if",.lp,.word a,.equal true false,.sign true,.word "Infinity",.rp,.lc,
    .word a,.gt,.decimal 0,.semi,.rc] ts
  let ts ← eat [.word "else",.word "if",.lp,.word a,.logical .coalesce,.decimal 0,
    .rp,.lc,.word a,.gt,.word "Math",.dot,.word "max",.lp,
    .word size,.sign false,.word a,.comma,.decimal 0,.rp,.semi,.rc] ts
  let ts ← eat [.word "else",.lc,.word a,.gt,.word "Math",.dot,.word "min",.lp,
    .word a,.comma,.word size,.rp] ts
  let ts ← BigIntMethod.Parser.blockEnd ts
  let ts ← eat (bounds (.decimal 0) a size) ts
  return (a,ts)

def clampEnd (used : List String) (int length size a : String) (ts : Tokens) :
    Option (String × String × Tokens) := do
  let (len,ts) ← binding used ts
  let ts ← eat [.word length,.equal true false,.word "undefined",.word "?",.word size,
    .colon,.word int,.lp,.word length,.rp,.semi] ts
  let ts ← eat [.word len,.gt,.word "Math",.dot,.word "min",.lp,.word "Math",.dot,
    .word "max",.lp,.word len,.comma,.decimal 0,.rp,.comma,.word size,.rp,.semi] ts
  let ts ← eat (bounds (.decimal 0) len size) ts
  let (last,ts) ← binding (len :: used) ts
  let ts ← eat [.word "Math",.dot,.word "min",.lp,.word a,.sign false,.word len,
    .comma,.word size,.rp,.semi] ts
  let ts ← eat (bounds (.word a) last size) ts
  return (len,last,ts)

def segment (used : List String) (s a last : String) (ts : Tokens) : Option Tokens := do
  let (result,ts) ← binding used ts
  let ts ← eat [.word s,.dot,.word "substring",.lp,.word a,.comma,.word last,.rp,.semi] ts
  let ts ← eat (assertion ++ [.word result,.dot,.word "length",.comma,.word last,
    .sign true,.word a,.rp,.semi,.word "for",.lp]) ts
  let (i,ts) ← binding (result :: used) ts
  let ts ← eat [.decimal 0,.semi,.word i,.logical .coalesce,.word result,.dot,
    .word "length",.semi,.question,.word i,.rp,.lc] ts
  eat (assertion ++ [.word result,.lb,.word i,.rb,.comma,.word s,.lb,.word a,
    .sign false,.word i,.rb,.rp,.semi,.rc,.word "return",.word result,.semi,.rc]) ts

def reference (int : String) : Reader String
  | .word "function" :: .word fn :: .lp :: .word s :: .comma :: .word start ::
      .comma :: .word length :: .rp :: .lc :: ts => do
    guard (fresh [int] fn && fresh [fn,int] s && fresh [s,fn,int] start &&
      fresh [start,s,fn,int] length)
    let scope := [length,start,s,fn,int]
    let ts ← eat (typeofCheck s "string") ts
    let (size,ts) ← binding scope ts
    let ts ← eat [.word s,.dot,.word "length",.semi] ts
    let (a,ts) ← clampStart (size :: scope) int start size ts
    let used := a :: size :: scope
    let (len,last,ts) ← clampEnd used int length size a ts
    let rest ← segment (last :: len :: used) s a last ts
    return (fn,rest)
  | _ => none

end JsProof.Test262.StringSubstrReference.Parser
