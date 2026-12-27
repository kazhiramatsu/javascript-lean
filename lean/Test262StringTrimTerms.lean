import Test262StringTrimApply

/-! String trimming observations shared by the receiver profiles. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringTrim.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open BigIntMethod.Parser (close)

def beginSame : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => some xs
  | _ => none

def explicit : Tokens → Option Tokens
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word "trim" ::
      .dot :: .word "call" :: .lp :: tail => some tail
  | _ => none

def expected : Reader Text
  | .comma :: .text result :: xs => do return (result,← close none xs)
  | _ => none

def member (name methodName : String) : Reader Text := fun ts => do
  let .word held :: .dot :: .word field :: .lp :: .rp :: xs ← beginSame ts | none
  guard (name = held ∧ field = methodName)
  expected xs

def loaned (name : String) (ts : Tokens) : Option Text := do
  let .word held :: .rp :: tail ← explicit (← beginSame ts) | none
  guard (name = held)
  let (result,[]) ← expected tail | none
  return result

def legal (n : String) :=
  Realm.scriptIdentifier n && !["arguments","eval","undefined","assert"].contains n

end JsProof.Test262.StringTrim.Parser
