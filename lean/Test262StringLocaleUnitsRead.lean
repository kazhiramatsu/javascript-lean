import Test262StringLocaleUnitsLoop
import Test262StringLiteralScan

/-! Only fixed literal receivers and names. The fallback code in
each error branch is parsed too. The argument spelling is checked
on decoded UTF-16 code units. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringLocaleUnits
open Objects
open Values (Text Number)
open StringLocaleEquivalence (initial literal Listed listed site to_text)
open Strings.Collation (Collator)
open Strings.Collation.Scale
open StringCalls (ops)

abbrev Tokens := List Lex.Kind
abbrev lexAll := StringLiteralScan.lexAll

def lines : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ⟨.question,_,true⟩ :: _ => false
  | _ :: ts => lines ts

def texts : Tokens → Option (Rows × Tokens)
  | .text x :: .rb :: .semi :: ts => some ([x],ts)
  | .text x :: .comma :: ts => do
    let (xs,tail) ← texts ts
    return (x::xs,tail)
  | _ => none

def beginLoop : Tokens → Option Tokens
  | .word "var" :: .word "i" :: .semi :: .word "for" :: .lp :: .word "i" :: .gt ::
    .decimal 0 :: .semi :: .word "i" :: .logical .coalesce :: .word "thisValues" :: .dot ::
    .word "length" :: .semi :: .word "i" :: .question :: .rp :: .lc :: .word "var" ::
    .word "thisValue" :: .gt :: .word "thisValues" :: .lb :: .word "i" :: .rb :: .semi ::
    ts => some ts
  | _ => none

def condition (left right : Tokens → Option Tokens) : Tokens → Option Tokens
  | .word "if" :: .lp :: .word "thisValue" :: .dot :: .word "localeCompare" :: .lp :: ts => do
    let .rp :: .equal true true :: .word "thisValue" :: .dot ::
      .word "localeCompare" :: .lp :: ts ← left ts | none
    let .rp :: .rp :: .lc :: .word "throw" :: .word "new" ::
      .word "Test262Error" :: .lp :: .text _ :: .rp :: .semi :: .rc :: tail ← right ts | none
    return tail
  | _ => none

def undef : Tokens → Option Tokens
  | .word "undefined" :: ts => some ts
  | _ => none

def written : Tokens → Option Tokens
  | .text s :: ts => if s = spelling then some ts else none
  | _ => none

def reversedTest (x y : Text) : Tokens → Option Program
  | .word "if" :: .lp :: .word "str1" :: .dot :: .word "localeCompare" ::
    .lp :: .word "str2" :: .rp :: .equal true negate :: .sign true :: .word "str2" ::
    .dot :: .word "localeCompare" :: .lp :: .word "str1" :: .rp :: .rp :: .lc :: ts => do
    let [.word "throw",.word "new",.word "Test262Error",.lp,.text _,.sign false,.word "str1",
      .dot,.word "localeCompare",.lp,.word "str2",.rp,.rp,.semi,.rc] := ts | none
    return .reverse x y negate
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word "thisValues" :: .gt :: .lb :: ts => do
    let (xs,tail) ← texts ts
    let t ← condition some undef (← beginLoop tail)
    let [.rc] ← condition undef written t | none
    return .iterate xs
  | .word "var" :: .word "str1" :: .gt :: .text x :: .semi ::
    .word "var" :: .word "str2" :: .gt :: .text y :: .semi :: ts => reversedTest x y ts
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (lines ts)
  read (ts.map Lex.Token.kind)

end JsProof.Test262.StringLocaleUnits
