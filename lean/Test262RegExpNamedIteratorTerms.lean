import Test262RegExpNamedIteratorRun
import Test262RegExpArrowScan

/-! The nested arrows are accepted only with distinct lexical names.
Every read must refer to its actual parameter. Line-sensitive tokens
are checked before dropping source locations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open TypedArrayBrands (Reader Tokens)

def safe (s : String) :=
  StringPattern.Parser.safe s &&
    !["INFINITY","buildString","printCodePoint","printStringCodePoints","testPropertyEscapes",
      "testPropertyOfStrings","testExtendedCharacterClass","matchValidator"].contains s

def acceptNames (xs : List String) : Bool :=
  match xs with
  | [] => true
  | x :: tail => safe x && !tail.contains x && acceptNames tail

def observer (captured : String) : Reader String
  | .word "return" :: .word value :: .word "=>" :: .word "assert" :: .dot ::
      .word "compareArray" :: .lp :: .word a :: .comma :: .word b ::
      .rp :: .semi :: .rc :: .rp :: .rp :: .semi :: .rc :: ts => do
    guard (a == value && b == captured)
    return (value,ts)
  | _ => none

def header : Reader Names
  | .word "function" :: .word f :: .lp :: .word i :: .comma :: .word e :: .rp ::
      .lc :: .word "assert" :: .dot :: .word "compareIterator" :: .lp ::
      .word iter :: .comma :: .word expected :: .dot :: .word "map" ::
      .lp :: .word c :: .word "=>" :: .lc :: ts => do
    guard (i == iter && e == expected)
    let (v,tail) ← observer c ts
    guard (acceptNames [f,i,e,c,v])
    return (⟨f,i,e,c,v⟩,tail)
  | _ => none

def pattern (raw : String) : Option Text := do
  let '/' :: chars := bytes raw | none
  let 'g' :: '/' :: rev := chars.reverse | none
  guard (!rev.isEmpty && rev.length ≤ 160 && rev.all fun c =>
    32 ≤ c.toNat && c.toNat < 127 && c != '/')
  let source := rev.reverse.map Char.toNat
  guard (RegExpLabel.compile source [103]).isSome
  return source

end JsProof.Test262.RegExpNamedIterator
