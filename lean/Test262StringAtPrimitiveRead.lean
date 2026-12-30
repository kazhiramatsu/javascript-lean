import Test262StringAtPrimitiveRun
import Test262StringPatternSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringAtPrimitive
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open Values (Datum)

abbrev lexAll := RegExpScan.lexAll

def argument : Reader (Option Value)
  | .word "function"::.lp::.rp::.lc::.rc::t => some (none,t)
  | .lb::.rb::t => some (some .empty,t)
  | t => do
    let (d,t) ← StringPattern.Parser.primitive t
    return (some (.plain d),t)

def expected : Reader Datum
  | .text s::t => some (.text s,t)
  | .word "undefined"::t => some (.undef,t)
  | _ => none

def row (id : String) : Reader Test
  | .word "assert"::.dot::.word "sameValue"::.lp::.word recv::.dot::.word "at"::.lp::t => do
    guard (recv = id)
    let (v,.rp::.comma::t) ← argument t | none
    let (out,.comma::.text _::.rp::.semi::t) ← expected t | none
    return (⟨v,out⟩,t)
  | _ => none

def rows (id : String) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← row id ts
    return q :: (← rows id n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let .word "assert"::.dot::.word "sameValue"::.lp::.word "typeof"::.word "String"::.dot::t :=
    ts.map Lex.Token.kind | none
  let .word "prototype"::.dot::.word "at"::.comma::.text kind::.rp::.semi::t := t | none
  let .word "let"::.word id::.gt::.text s::.semi::t := t | none
  guard (safe id)
  let (q,t) ← row id t
  return ⟨kind,s,q::(← rows id t.length t)⟩

end JsProof.Test262.StringAtPrimitive
