import Test262StringNormalArgumentRun

/-! Restrict all operands to side-effect-free string literals and
consume the full guarded function including every assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalArgument
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringNormalMethod (enter Entered entered fn)
open StringMethodLoan (Site)
open StringSplit (gate gated Gate fields computed Fields slots Dense dense)
abbrev lexAll := RegExpArrowScan.lexAll

def additions : Nat → Reader (List Text)
  | k+1,.sign false::.text x::xs => do
    let (rest,ts) ← additions k xs
    return (x::rest,ts)
  | _,.rp::xs => some ([],.rp::xs)
  | _,_ => none

def expression : Reader Expr
  | .text s::.dot::.word "split"::.lp::.text q::.rp::.dot::.word "join"::
    .lp::.text binder::.rp::ts => some (.splitJoin s q binder,ts)
  | .text s::.dot::.word "replace"::.lp::.text q::.comma::.text r::.rp::ts =>
    some (.replace s q r,ts)
  | .text s::.sign false::.text x::ts => do
    let (xs,ts) ← additions 15 ts
    return (.plus s (x::xs),ts)
  | _ => none

def row : Reader Row
  | .word "assert"::.dot::.word "sameValue"::.lp::.text s::.dot::.word "normalize"::.lp::xs => do
    let (e,.rp::.comma::.text v::.rp::.semi::ts) ← expression xs | none
    return (⟨s,e,v⟩,ts)
  | _ => none

def sequence (name : String) : Nat → Tokens → Option (List Row)
  | _,.rc::ts => if StringNormalMethod.suffix name (.rc::ts) then some [] else none
  | n+1,ts => do
    let (x,ts) ← row ts
    return x::(← sequence name n ts)
  | 0,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "function"::.word n::.lp::.rp::.lc::xs := ts.map Lex.Token.kind | none
  guard (StringNormalMethod.fresh [] n)
  let (first,tail) ← row xs
  return ⟨n,first::(← sequence n 31 tail)⟩

end JsProof.Test262.StringNormalArgument
