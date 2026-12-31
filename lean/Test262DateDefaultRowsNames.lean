import Test262DateDefaultRowsProgram
import Test262DateDefaultRowsLex

/-! Preserve ReturnStatement line restrictions. The only implicit semicolon is a function expression assignment ending before an assertion on a later line. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

abbrev Tokens := List Lex.Kind
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def project : Lex.Tokens → Option Tokens
  | [] => some []
  | ⟨.word "return",_,_⟩::⟨_,_,true⟩::_ => none
  | ⟨.rc,_,_⟩::⟨.word "assert",_,true⟩::ts => do
    return .rc::.semi::.word "assert"::(← project ts)
  | t::ts => do return t.kind::(← project ts)

def testName (s : String) : Bool :=
  match bytes s with
  | 't'::'e'::'s'::'t'::_ => true
  | _ => false

def dateName : String → Bool
  | "d" | "d2" | "d3" => true
  | _ => false

def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def small (n : Nat) := decide (n ≤ 9007199254740991)

def scalar : Reader Scalar
  | .decimal n::ts => if n ≤ 9007199254740991 then some (.natural n,ts) else none
  | .text s::ts => some (.text s,ts)
  | _ => none

def dormant : Reader Datum
  | .fraction 85 e::ts => if e = -1 then some (.number (.ofBits 0x4021000000000000),ts) else none
  | ts => do
    let (v,rest) ← scalar ts
    return (v.datum,rest)

def constructor : Tokens → Option Tokens
  | .word "new"::.word "Date"::.lp::.decimal 2010::.comma::.decimal 1::.comma::
    .decimal 1::.rp::ts => some ts
  | _ => none

def setup : Tokens → Option Tokens
  | .word "function"::.word "allTests"::.lp::.word "Date"::.rp::.lc::
    .word "var"::.word "DS"::.gt::ts => do
    let .dot::.word "toString"::.lp::.rp::.semi::rest ← constructor ts | none
    return rest
  | _ => none

end JsProof.Test262.DateDefaultRows
