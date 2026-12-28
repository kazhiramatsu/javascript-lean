import Test262RegExpUnicodeExecTerms
import Test262RegExpUnicodeScan

/-! Direct, named and explicitly initialized Unicode literals.
Bindings are fresh and the final assertion consumes the script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpUnicodeExec
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open RegExpWord.Parser (fresh)
open RegExpParts.Parser (fixed)
open RegExpUnicodeMatch.Parser (literal)
open BigIntMethod.Parser (close blockEnd)

def expression (p : RegExpSyntax.Literal) (name : String) (xs : Tokens) :
    Option Program := do
  let (input,.semi :: xs) ← method none xs | none
  return ⟨p,.clean,input,← all none none (some name) xs⟩

def invoke (name : String) (b : Binding) : TypedArrayBrands.Reader Values.Text
  | .word id :: xs => do
    guard (id = name)
    method b xs
  | _ => none

def request (p : RegExpSyntax.Literal) (name : String) (b : Binding)
    (op : RegExpCursor.Setup) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
      .comma :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (input,xs) ← invoke name b xs
    let [] ← close none (← blockEnd xs) | none
    return ⟨p,op,input,[.locked]⟩
  | .word "var" :: .word result :: .gt :: xs => do
    guard (fresh (used name b) result)
    let (input,.semi :: xs) ← invoke name b xs | none
    return ⟨p,op,input,← all (some name) b (some result) xs⟩
  | xs => do
    let (input,.semi :: xs) ← invoke name b xs | none
    return ⟨p,op,input,← all (some name) b none xs⟩

def read : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word pat :: xs => do
    let (s,.comma :: .word "null" :: xs) ← method none xs | none
    let [] ← close none xs | none
    return ⟨← literal pat,.clean,s,[.miss]⟩
  | .word "var" :: .word name :: .gt :: .word pat :: xs => do
    guard (fresh fixed name)
    let p ← literal pat
    match xs with
    | .semi :: xs =>
      let (b,xs) ← declare name xs
      let (op,xs) ← RegExpCursor.Parser.setup name xs
      request p name b op xs
    | xs => expression p name xs
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpUnicodeExec
