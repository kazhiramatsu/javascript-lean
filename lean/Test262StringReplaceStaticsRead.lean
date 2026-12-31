import Test262StringReplaceStaticsCall

/-! Read any number of subsequent template substitutions before the
single complete for-in statement. Additional expressions are rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceStatics
open Objects
open Values (Text Number)
open Strings (allowed allowed_iff)
open RegExpLegacySnapshot (saved Preserved preserved)
open RegExpLegacyAccess (Convert World)
open Strings.Functional (Job)
open Strings.Replacement (positions)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpScan.lexAll

def expression : Reader (List Text)
  | .text piece :: .sign false :: ts => do
    let (rest,tail) ← expression ts
    return (piece :: rest,tail)
  | .text piece :: ts => some ([piece],ts)
  | _ => none

def template : Reader Substitution
  | .word "replaceValue" :: .gt :: ts => do
    let (parts,.semi :: xs) ← expression ts | none
    let (wanted,.rp :: .semi :: rest) ← expression (← assignment xs) | none
    return (⟨parts,wanted⟩,rest)
  | _ => none

def last : Tokens → Bool
  | [.word "for",.lp,.word "var",.word "ident",.word "in",.word "before",.rp,
    .word "assert",.dot,.word "sameValue",.lp,.word "RegExp",.lb,.word "ident",.rb,
    .comma,.word "before",.lb,.word "ident",.rb,.rp,.semi] => true
  | _ => false

def statements : Nat → Tokens → Option (List Substitution)
  | 0,_ => none
  | n+1,ts => do
    if last ts then return []
    let (command,tail) ← template ts
    return command :: (← statements n tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (safe ts)
  let (s,tail) ← seed (ts.map Lex.Token.kind)
  let (q,tail) ← lambda tail
  return ⟨s,q,← statements tail.length tail⟩

end JsProof.Test262.StringReplaceStatics
