import Test262RegExpBufferQuantifierModel
import Test262RegExpArrowScan

/-! Closed pair of nested for loops. All names in the body and the
array reads are checked. Both tables are nonempty dense string literals.
The scanner enforces the line restriction before postfix increment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpBufferQuantifier
open Objects RegExpBuffer
open Values (Text)
open Negative.RegExp (Permitted)

abbrev Kinds := List Lex.Kind
abbrev lexAll := RegExpArrowScan.lexAll

def elements : Kinds → Option (List Text × Kinds)
  | .text s :: .rb :: .semi :: t => some ([s],t)
  | .text s :: .comma :: t => do
    let (xs,rest) ← elements t
    return (s :: xs,rest)
  | _ => none

def table (name : String) : Kinds → Option (List Text × Kinds)
  | .word "var" :: .word x :: .gt :: .lb :: t =>
    if name == x then elements t else none
  | _ => none

def header (index array : String) : Kinds → Option Kinds
  | .word "for" :: .lp :: .word "var" :: .word x :: .gt :: .decimal 0 :: .semi ::
    .word y :: .logical .coalesce :: .word rows :: .dot :: .word "length" :: .semi ::
    .word z :: .question :: .rp :: .lc :: t =>
    if index == x && x == y && y == z && array == rows then some t else none
  | _ => none

def source : Kinds → Option Kinds
  | .word "var" :: .word "source" :: .gt ::
    .word "assertions" :: .lb :: .word "i" :: .rb :: .sign false ::
    .word "quantifiers" :: .lb :: .word "j" :: .rb :: .semi :: t => some t
  | _ => none

def asserted : Kinds → Option (Text × Kinds)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: .word "new" :: .word "RegExp" ::
    .lp :: .word "source" :: .comma :: .text f :: .rp :: .semi :: .rc :: .comma :: t =>
    some (f,t)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let (xs,t) ← table "assertions" (ts.map Lex.Token.kind)
  let (qs,t) ← table "quantifiers" t
  let t ← header "i" "assertions" t
  let t ← header "j" "quantifiers" t
  let (f,t) ← asserted (← source t)
  let [.text a,.sign false,.word "source",.sign false,.text b,.rp,.semi,.rc,.rc] := t | none
  return ⟨xs,qs,f,a,b⟩

end JsProof.Test262.RegExpBufferQuantifier
