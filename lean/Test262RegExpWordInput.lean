import Test262RegExpWordScan
import Test262StringMatchIteratorRead

/-! Direct RegExp.prototype[@@matchAll] on a fresh word literal.
The candidate list and expected indexes flow solely into the assertions.
The helpers' own global names may never be rebound. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.RegExpWord.Parser
open Values (Text)
open Objects.Strings.RegExpIteration (Match)
open TypedArrayBrands (Tokens Reader)
open StringMatchIterator.Parser (localName validators)

structure Bindings where
  regexp : String
  global : Bool
  name : String
  subject : Text

def fresh (used : List String) (name : String) := localName name && !used.contains name

def flag : String → Option Bool
  | "/\\w/" => some false
  | "/\\w/g" => some true
  | _ => none

def bindings (used : List String) : Reader Bindings
  | .word "var" :: .word r :: .gt :: .word pat :: .semi ::
      .word "var" :: .word n :: .gt :: .text s :: .semi :: xs => do
    guard (fresh used r ∧ fresh (r :: used) n)
    return (⟨r,← flag pat,n,s⟩,xs)
  | _ => none

def start (b : Bindings) : Tokens → Option Tokens
  | .word r :: .lb :: .word "Symbol" :: .dot :: .word "matchAll" :: .rb ::
      .lp :: .word n :: .rp :: xs => do
    guard (b.regexp = r ∧ b.name = n)
    return xs
  | _ => none

def compare : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "compareIterator" :: .lp :: xs => some xs
  | _ => none

def expected (b : Bindings) : Reader (List Match)
  | .comma :: .lb :: xs => do
    let (tests,.rp :: .semi :: tail) ← validators b.name b.subject xs.length xs | none
    return (tests,tail)
  | _ => none

end JsProof.Test262.RegExpWord.Parser
