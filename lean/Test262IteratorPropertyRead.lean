import Test262IteratorPropertyCheck
import Test262IteratorInput
import Test262SymbolDescriptorRead

/-! Accept one optional direct assertion followed by verifyProperty.
A single unshadowed variable refers to the prototype throughout.
The symbol syntax and the method's ordinary string key are disjoint. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.IteratorProperty
abbrev lexAll := StringRegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Assignments (ascii)

def before (name : String) : Reader (Option Test)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word n :: .dot :: .word "next" :: .comma :: .text s :: tail => do
    guard (name = n)
    return (some (.typeName s),← close none tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word n :: .lb ::
      .word "Symbol" :: .dot :: .word "toStringTag" :: .rb :: .comma :: .text s :: tail => do
    guard (name = n)
    return (some (.tag s),← close none tail)
  | ts => some (none,ts)

def property : Reader Field
  | .dot :: .word "next" :: .comma :: .text s :: xs => do
    if s = ascii "name" then return (.name,xs)
    guard (s = ascii "length")
    return (.length,xs)
  | .comma :: .word "Symbol" :: .dot :: .word "toStringTag" :: xs => some (.tag,xs)
  | .comma :: .text s :: xs => do
    guard (s = ascii "next")
    return (.method,xs)
  | _ => none

def read (ts : Tokens) : Option Program := do
  let ((name,subject),rest) ← IteratorObjects.Parser.parent ts
  let (test,.word "verifyProperty" :: .lp :: .word v :: tail) ← before name rest | none
  guard (v = name)
  let (p,.comma :: .lc :: xs) ← property tail | none
  let fields ← SymbolDescriptor.Parser.readFields 4 {} xs
  return ⟨subject,test,p,fields.value,
    ← fields.writable,← fields.enumerable,← fields.configurable⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.IteratorProperty
