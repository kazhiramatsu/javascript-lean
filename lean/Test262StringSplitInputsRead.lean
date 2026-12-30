import Test262StringSplitInputsRun
import Test262RegExpCartesian

/-! Each array assertion uses the same captured variable as receiver.
The text literal "undefined" is kept separate from an identifier. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitInputs
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplit (Dense dense Applied applied)

abbrev lexAll := RegExpArrowScan.lexAll

def term (name : String) : Reader Term
  | .word n :: ts => if n = name then some (.self,ts) else none
  | .text s :: ts => some (.literal s,ts)
  | _ => none

def separator (name : String) : Reader (Option Term)
  | .word "undefined" :: ts => some (none,ts)
  | ts => do
    let (v,t) ← term name ts
    return (some v,t)

def limit : Reader (Option Int)
  | .word "undefined" :: ts => some (none,ts)
  | .decimal n :: ts => do
    guard (n ≤ 9007199254740991)
    return (some (.ofNat n),ts)
  | .sign true :: .decimal n :: ts => do
    guard (0 < n ∧ n ≤ 9007199254740991)
    return (some (-Int.ofNat n),ts)
  | _ => none

def entries (name : String) : Nat → Reader (List Term)
  | _,.rb::ts => some ([],ts)
  | k+1,ts => do
    let (value,t) ← term name ts
    match t with
    | .rb::xs => return ([value],xs)
    | .comma::xs =>
      let (vs,tail) ← entries name k xs
      return (value::vs,tail)
    | _ => none
  | _,_ => none

def rows (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,.word "assert"::.dot::.word "compareArray"::.lp::.word n::.dot::.word "split"::.lp::ts => do
    guard (n = name)
    let (sep,.comma::ts) ← separator name ts | none
    let (bound,.rp::.comma::.lb::ts) ← limit ts | none
    let (answers,.rp::.semi::ts) ← entries name 12 ts | none
    return ⟨sep,bound,answers⟩ :: (← rows name k ts)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var"::.word name::.gt::.text s::.semi::xs := ts.map Lex.Token.kind | none
  guard (RegExpSymbolCall.fresh ["compareArray","Test262Error","$262"] name)
  let lines ← rows name 12 xs
  guard (!lines.isEmpty)
  return ⟨name,s,lines⟩

end JsProof.Test262.StringSplitInputs
