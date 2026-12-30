import Test262RegExpCaseProbeSite
import ObjectRegExpCharacterValue

/-! Full source grammar for direct single-character tests. Admit
plain, captured or positively repeated captured expressions, with
exactly one input unit. Hex escapes have fixed width in both modes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseProbe
open Objects
open Values (Text)
open Objects.RegExpFold (Enclosure)
open TypedArrayBrands (Tokens Reader)
open RegExpLegacyCase (Mode accepts Canonicalized)
open RegExpSimple (Edition compiled)
open RegExpCursor (initial create Context Method)
open RegExpSteps (ops)
open StringScripts (World)
open RegExpUnicodeExec (primitive)

abbrev lexAll := RegExpUnicodeScan.lexAll

def single : Text → Option Nat
  | [c] => if RegExpCharacter.ordinary false c && c != 92 then some c else none
  | [92,120,a,b] => do
    return 16 * (← RegExpIdentifier.digit a) + (← RegExpIdentifier.digit b)
  | [92,117,a,b,c,d] => do
    let (n,[]) ← RegExpIdentifier.fixed [a,b,c,d] | none
    return n
  | _ => none

def site (source : String) (c : Nat) (expected : Bool) : Option Site := do
  let lit ← RegExpModifier.spelling source
  let (enc,body) ← RegExpFoldEdge.inside lit.pattern
  let p : Site := ⟨enc,lit.code,← single body,c,expected⟩
  guard p.accepted
  return p

abbrev Program := List Site

def groups : Tokens → Option Program
  | [] => some []
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word rx ::
    .dot :: .word "test" :: .lp :: .text [c] :: .rp :: .comma :: .word b ::
    .rp :: .semi :: tail => do
    guard (b == "true" || b == "false")
    return (← site rx c (b == "true")) :: (← groups tail)
  | _ => none

def readAt (offset : Nat) (ts : Lex.Tokens) : Option Program := do
  let xs := ts.map Lex.Token.kind
  let tail ← if offset = 0 then RegExpFoldEdge.header xs else some xs
  guard (!tail.isEmpty)
  groups tail

abbrev parse := readAt 0

end JsProof.Test262.RegExpCaseProbe
