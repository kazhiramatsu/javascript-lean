import Test262RegExpPartsTerms

/-! A sequence of checked failures or repeated assignments to a
single declared result binding. The final assertion must consume the
entire file. An optional conversion object has a distinct binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpParts
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open RegExpProtocol.Parser (declaration)

def rows (ref : Option String) (result : Option String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,ts => do
    match result with
    | none =>
      let (r,tail) ← failure ref ts
      return r :: (← rows ref none k tail)
    | some name =>
      let .word out :: .gt :: xs := ts | none
      guard (out = name)
      let (r,tail) ← success ref name xs
      return r :: (← rows ref (some name) k tail)
  | _,_ => none

def statements (ref : Option String) : Tokens → Option (List Row)
  | .word "var" :: .word out :: .semi :: xs => do
    guard (fresh fixed out ∧ ref ≠ some out)
    rows ref (some out) xs.length xs
  | .word "var" :: .word out :: .gt :: xs => do
    guard (fresh fixed out ∧ ref ≠ some out)
    let (r,tail) ← success ref out xs
    return r :: (← rows ref (some out) tail.length tail)
  | xs => rows ref none xs.length xs

def read (ts : Tokens) : Option Program := do
  let ((ref,fields),xs) ← declaration ts
  guard (!ref.any (fun name => fixed.contains name))
  let body ← statements ref xs
  guard (!body.isEmpty)
  return ⟨fields,body⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpParts
