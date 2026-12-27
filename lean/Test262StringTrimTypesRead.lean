import Test262StringTrimTypesRun

/-! A new Error with an optional string message or an immediately
invoked function with no parameters returning its own arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringTrimTypes
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open StringTrim.Parser (loaned legal)
abbrev lexAll := StringCreationScan.lexAll

def input : Reader Source
  | .word "new" :: .word "Error" :: .lp :: .rp :: xs => some (.error none,xs)
  | .word "new" :: .word "Error" :: .lp :: .text msg :: .rp :: xs =>
    some (.error (some msg),xs)
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .word "arguments" :: xs => do
    let .lp :: tail ← blockEnd xs | none
    let (ds,rest) ← StringCreation.Parser.items false (tail.length+1) tail
    return (.args ds,rest)
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: xs => do
    guard (legal name)
    let (a,.semi :: ys) ← input xs | none
    return ⟨a,← loaned name ys⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.StringTrimTypes
