import Test262StringSpaceTrimRun

/-! A closed fromCharCode call, followed by trims of the saved
variable and left-associated sums of that variable and strings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSpaceTrim
open Objects
open Values (Text)
open StringScripts (World getter)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringTrim (locate located examine examined Trimmed)

abbrev lexAll := StringCreationScan.lexAll

def codes : Nat → Reader (List Nat)
  | n+1,.decimal x::ts => do
    guard (x ≤ 9007199254740991)
    match ts with
    | .rp::xs => return ([x],xs)
    | .comma::xs =>
      let (rest,tail) ← codes n xs
      return (x::rest,tail)
    | _ => none
  | _,_ => none

def input (name : String) : Reader (Option Text)
  | .text s::ts => some (some s,ts)
  | .word n::ts => if n = name then some (none,ts) else none
  | _ => none

def terms (name : String) (used : Bool) : Nat → Reader (List StringPlus.Term)
  | _,.rp::ts => if used then some ([],ts) else none
  | k+1,.sign false::ts => do
    let (v,ts) ← input name ts
    let (rest,tail) ← terms name (used || v.isNone) k ts
    let t : StringPlus.Term := match v with
      | none => .prior
      | some s => .literal (.text s)
    return (t::rest,tail)
  | _,_ => none

def subject (name : String) : Reader (Option Text × List StringPlus.Term)
  | .lp::ts => do
    let (v,tail) ← input name ts
    let (xs,rest) ← terms name v.isNone 10 tail
    return ((v,xs),rest)
  | .word n::ts => if n = name then some ((none,[]),ts) else none
  | _ => none

def assertions (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,.word "assert"::.dot::.word "sameValue"::.lp::ts => do
    let ((head,rest),.dot::.word "trim"::.lp::.rp::.comma::.text s::.rp::.semi::tail) ←
      subject name ts | none
    return ⟨head,rest,s⟩::(← assertions name n tail)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var"::.word name::.gt::.word "String"::.dot::.word "fromCharCode"::.lp::tail :=
    ts.map Lex.Token.kind | none
  guard (RegExpSymbolCall.fresh ["$262","Test262Error","Symbol"] name)
  let (xs,.semi::tail) ← codes 80 tail | none
  let checks ← assertions name 12 tail
  guard (!checks.isEmpty)
  return ⟨name,xs,checks⟩

end JsProof.Test262.StringSpaceTrim
