import Test262RegExpItemsRun

/-! Array rows use a scoped result and, optionally, a separate named
matcher. Freshness and exact references are checked at each use.
The literal parser is a parameter for future matching grammars. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpItems
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open Objects (Key)
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)
open RegExpProtocol.Parser (computed)
open RegExpWord.Parser (fresh)

def fixed := ["Array","Object","Symbol","RegExp","eval","arguments"]

def field : Reader Key
  | .dot :: .word "index" :: xs => some (Objects.RegExpUnit.indexKey,xs)
  | .dot :: .word "input" :: xs => some (Objects.RegExpUnit.inputKey,xs)
  | .dot :: .word "length" :: xs => some (Objects.Assign.lengthKey,xs)
  | .lb :: .decimal n :: .rb :: xs => do
    guard (n < Objects.Arrays.maxLength)
    return (Objects.Assign.indexKey n,xs)
  | _ => none

def goal (result : String) : Reader Goal
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp :: .word name ::
      .comma :: .word "null" :: xs
  | .word "assert" :: .lp :: .word name :: .word "!==" :: .word "null" :: xs => do
    guard (name = result)
    return (.nonNull,← close none xs)
  | .word "assert" :: .lp :: .word "Array" :: .dot :: .word "isArray" ::
      .lp :: .word name :: .rp :: xs => do
    guard (name = result)
    return (.brand,← close none xs)
  | .word "assert" :: .lp :: .bang :: .word "Object" :: .dot :: .word "prototype" ::
      .dot :: .word "hasOwnProperty" :: .dot :: .word "call" :: .lp ::
      .word name :: .comma :: .text k :: .rp :: xs => do
    guard (name = result)
    return (.missing (.string k),← close none xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: ts => do
    guard (name = result)
    let (k,.comma :: xs) ← field ts | none
    let (d,tail) ← literal xs
    return (.value k d,← close none tail)
  | _ => none

def more (result : String) : Nat → Tokens → Option (List Goal)
  | _,[] => some []
  | n+1,ts => do
    let (g,tail) ← goal result ts
    return g :: (← more result n tail)
  | _,_ => none

def invoke (name : String) (ts : Tokens) : Option (Text × List Goal) := do
  let .lp :: .text s :: .rp :: .semi :: xs ← computed .matches ts | none
  let (g,tail) ← goal name xs
  return (s,g :: (← more name tail.length tail))

def read {α β : Type} (pattern : String → Option α)
    (make : α → RegExpCursor.Setup → Text → List Goal → β) : Tokens → Option β
  | .word "var" :: .word left :: .gt :: .word source :: ts => do
    guard (fresh fixed left)
    let p ← pattern source
    match ts with
    | .semi :: .word "var" :: .word result :: .semi :: xs =>
      guard (fresh (left :: fixed) result)
      let (op,.word out :: .gt :: .word rx :: tail) ← RegExpCursor.Parser.setup left xs | none
      guard (result = out ∧ left = rx)
      let (s,goals) ← invoke result tail
      return make p op s goals
    | xs =>
      let (s,goals) ← invoke left xs
      return make p .clean s goals
  | _ => none

end Parser

def parse (ts : Lex.Tokens) :=
  Parser.read RegExpSyntax.literal Program.mk (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpItems
