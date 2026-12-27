import Test262StringWithRun

/-! One holder binding, pure assignment operands and complete
readback guards. The common scanner rejects line breaks before ++. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringWith
open TypedArrayBrands (Reader Tokens)
open Values (Datum)
open StringSurface.Parser (ordinary fresh)
open StringCreation.Parser (datum)
abbrev lexAll := StringCreationScan.lexAll

namespace Parser

def environment (n : String) : StringSurface.Parser.Scope := [(n,.wrapper)]

def lengthTest (name : String) (ts : Tokens) : Option Tokens := do
  let (.test (.localName r) (.inspect k .present),xs) ← ordinary (environment name) ts | none
  guard (r = name ∧ k = Objects.Assign.lengthKey)
  return xs

def readback (name : String) : Reader Datum := fun ts => do
  let (.test (.localName r) (.compare k false d),xs) ← ordinary (environment name) ts | none
  guard (r = name ∧ k = Objects.Assign.lengthKey)
  return (d,xs)

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "String" ::
      .lp :: .text s :: .rp :: .semi :: ts => do
    guard (fresh [] name && !["NaN","length"].contains name)
    let (a,.word r :: .dot :: .word "length" :: .gt :: xs) ← readback name (← lengthTest name ts)
      | none
    guard (r = name)
    let (put,.semi :: ys) ← datum xs | none
    let (b,.word "with" :: .lp :: .word holder :: .rp :: .word "length" :: .gt :: zs) ←
      readback name ys | none
    guard (holder = name)
    let (via,.semi :: rest) ← datum zs | none
    let (c,.word target :: .dot :: .word "length" :: .question :: .semi :: last) ←
      readback name rest | none
    guard (target = name)
    let (d,[]) ← readback name last | none
    return ⟨s,a,put,b,via,c,d⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.StringWith
