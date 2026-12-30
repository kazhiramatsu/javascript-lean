import Test262RegExpPairKeysTerms

/-! The parser consumes a complete chain of assertions for each new
binding or reassignment. No additional statements may be skipped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpNameScan (Tokens Reader)
open RegExpNameAccess.Parser (endAssert)
open RegExpGroupView.Parser (keyList)

def keyCheck (name : String) : Reader KeyCheck
  | .word "assert"::.dot::.word "compareArray"::.lp::.word "Object"::.dot::.word "keys"::
    .lp::.word owner::.dot::.word "exec"::.lp::.text input::.rp::.dot::.word "groups"::
    .rp::.comma::.lb::t => do
    guard (name == owner)
    let (ks,rest) ← keyList t.length t
    return (⟨input,ks⟩,(← endAssert rest).2)
  | _ => none

def collect {A : Type} (read : Reader A) : Nat → Tokens → Option (List A)
  | _,[] => some []
  | n+1,t => do
    let (x,rest) ← read t
    return x :: (← collect read n rest)
  | _,_ => none

def sequence (name : String) : Nat → Reader (List Expect)
  | n+1,.word "assert"::t => do
    let (q,rest) ← expect name (.word "assert"::t)
    let (qs,last) ← sequence name n rest
    return (q::qs,last)
  | _,t => some ([],t)

def requests (name : String) : Nat → Tokens → Option (List Request)
  | _,[] => some []
  | n+1,.word id::.gt::t => do
    guard (name == id)
    let (e,.semi::t) ← expression t | none
    let (checks,rest) ← sequence name t.length t
    guard (!checks.isEmpty)
    return ⟨e,checks⟩ :: (← requests name n rest)
  | _,_ => none

end JsProof.Test262.RegExpPairKeys
