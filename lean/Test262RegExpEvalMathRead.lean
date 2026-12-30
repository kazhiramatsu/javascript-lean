import Test262RegExpEvalMathRun
import Test262RegExpInvalidRead

/-! A single fixed fresh var name. No alias, shadowing declaration,
receiver substitution or additional evaluated expression is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalMath
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringFlags (Scope prototype)
open Assignments (ascii)
open RegExpConstructor (Ops ready raw zero sourceKey)

open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

abbrev lexAll := RegExpScan.lexAll

def flag : String → Option RegExpFlags.Flag
  | "global" => some .global
  | "ignoreCase" => some .ignoreCase
  | "multiline" => some .multiline
  | "sticky" => some .sticky
  | "dotAll" => some .dotAll
  | "unicode" => some .unicode
  | "unicodeSets" => some .sets
  | "hasIndices" => some .indices
  | _ => none

def query : Reader Query
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "__re" :: .dot :: .word "lastIndex" :: .comma :: .decimal n :: tail => do
    guard (n ≤ 1)
    return (.index n,← close none tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "__re" :: .dot :: .word field :: .comma :: .word literal :: tail => do
    guard (literal = "true" ∨ literal = "false")
    return (.flag (← flag field) (literal == "true"),← close none tail)
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp :: .word "typeof" ::
      .word "__re" :: .dot :: .word "source" :: .comma :: .text s :: tail => do
    return (.differs s,← close none tail)
  | _ => none

def queries : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | k+1,ts => do
    let (q,rest) ← query ts
    return q :: (← queries k rest)
  | _,_ => none

def program : Tokens → Option Program
  | .word "var" :: .word "__re" :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
    .word "Math" :: .comma :: .word "eval" :: .lp :: .text src :: .rp :: .rp :: .semi :: ts => do
    let first :: rest ← queries ts.length ts | none
    return ⟨← RegExpEvalInvalid.argument src,first :: rest⟩
  | _ => none

def parse (ts : Lex.Tokens) := program (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpEvalMath
