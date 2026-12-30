import Test262RegExpDollarSuffixRun

/-! Only a fresh constructor and closed object-returning arrows are
recognized. The object keys are fixed and the index is a safe integer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpDollarSuffix
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text Frame library)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)

abbrev lexAll := RegExpArrowScan.lexAll

def assignment (name : String) : Reader (Text × Nat)
  | .word n::.dot::.word "exec"::.gt::.lp::.rp::.word "=>"::.lp::.lc::
    .decimal 0::.colon::.text matched::.comma::.word "length"::.colon::.decimal 1::.comma::
    .word "index"::.colon::.decimal i::.rc::.rp::.semi::ts => do
    guard (n = name ∧ i ≤ 9007199254740991)
    return ((matched,i),ts)
  | _ => none

def assertion (name : String) : Reader (Text × Text)
  | .word "assert"::.dot::.word "sameValue"::.lp::.text subject::.dot::.word "replace"::
    .lp::.word n::.comma::.text template::.rp::.comma::.text expected::.rp::.semi::ts => do
    guard (n = name ∧ template = RegExpReplace.apostrophe)
    return ((subject,expected),ts)
  | _ => none

def remaining (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,ts => do
    let ((matched,i),xs) ← assignment name ts
    let ((subject,expected),xs) ← assertion name xs
    return ⟨matched,i,subject,expected⟩ :: (← remaining name k xs)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "let"::.word n::.gt::.word "new"::.word "RegExp"::.lp::.rp::.semi::xs :=
    ts.map Lex.Token.kind | none
  guard (RegExpSymbolCall.fresh [] n)
  let rows ← remaining n 8 xs
  guard (!rows.isEmpty)
  return ⟨n,rows⟩

end JsProof.Test262.RegExpDollarSuffix
