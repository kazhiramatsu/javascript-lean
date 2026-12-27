import Test262RegExpWordIteratorRun
import Test262RegExpWordInput

/-! The same iterator binding is used by compareIterator and the
extra request. The latter result cannot shadow an earlier binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpWordIterator
abbrev lexAll := RegExpWordScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh bindings start compare expected)
open BigIntMethod.Parser (close)
open Values (Datum)

def last (it : String) (used : List String) : Reader (String × Datum)
  | .word "var" :: .word n :: .gt :: .word i :: .dot :: .word "next" :: .lp :: .rp ::
      .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word r :: .dot ::
      .word "value" :: .comma :: tail => do
    guard (fresh used n ∧ i = it ∧ r = n)
    let (d,rest) ← BoxedMethod.Parser.literal tail
    return ((n,d),← close none rest)
  | _ => none

def done (name : String) : Tokens → Option Bool
  | .word "assert" :: .lp :: xs => do
    let (yes,rest) := match xs with | .bang :: tail => (false,tail) | _ => (true,xs)
    let .word r :: .dot :: .word "done" :: tail := rest | none
    guard (r = name)
    let [] ← close none tail | none
    return yes
  | _ => none

def read (ts : Tokens) : Option Program := do
  let (b,.word "var" :: .word it :: .gt :: xs) ← bindings [] ts | none
  guard (fresh [b.regexp,b.name] it)
  let .semi :: rest ← start b xs | none
  let .word recv :: rest ← compare rest | none
  guard (recv = it)
  let (tests,tail) ← expected b rest
  let ((result,d),endOf) ← last it [it,b.regexp,b.name] tail
  return ⟨b.subject,b.global,tests,d,← done result endOf⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpWordIterator
