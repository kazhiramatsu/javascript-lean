import Test262StringTrimCallableRun
import Test262StringTrimTerms

/-! No call to the function itself occurs. Its body must nevertheless
be well-formed, and the type test must read the same local binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.StringTrimCallable
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (blockEnd)
open StringTrim.Parser (legal beginSame explicit expected)
abbrev lexAll := StringCreationScan.lexAll

def functionEnd : Tokens → Option Tokens
  | .rc :: xs => some xs
  | .word "return" :: .word "arguments" :: xs
  | .word "return" :: .text _ :: xs
  | .word "throw" :: .text _ :: xs => blockEnd xs
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word n :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (legal n)
    let .semi :: ys ← functionEnd xs | none
    let .word "typeof" :: .lp :: rest ← beginSame ys | none
    let .word name :: .rp :: .rp :: tail ← explicit rest | none
    guard (name = n)
    let (s,[]) ← expected tail | none
    return ⟨s⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.StringTrimCallable
