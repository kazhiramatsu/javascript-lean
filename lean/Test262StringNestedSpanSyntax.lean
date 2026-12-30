import Test262StringNestedSpanRun

/-! The argument AST cannot introduce extra coercions or a shadowed
reference. The message must repeat exactly the admitted call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringNestedSpan
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open Values (Text)

abbrev lexAll := RegExpScan.lexAll

def localName (id : String) := safe id && id != "Math"

inductive Context where
  | borrowed (self : String)
  | captured (obj x : String) (n : Nat) (v : Text)

def start : Reader Context
  | .word "var"::.word obj::.gt::.word "Math"::.semi::.word target::.dot::.word "substring"::
      .gt::.word "String"::.dot::.word "prototype"::.dot::.word "substring"::.semi::t => do
    guard (localName obj && target == obj)
    return (.borrowed obj,t)
  | .word "var"::.word obj::.gt::.lc::.word "valueOf"::.colon::.word "function"::.lp::.rp::
      .lc::.word "return"::.decimal n::.semi::.rc::.rc::.semi::.word "var"::.word x::.gt::
      .text s::.semi::t => do
    guard (localName obj && localName x && x != obj)
    guard (n ≤ 9007199254740991)
    return (.captured obj x n s,t)
  | _ => none

def call : Context → Reader (Nat × Nat)
  | .borrowed obj,.word r::.dot::.word "substring"::.lp::.word "Math"::.dot::.word "PI"::
      .comma::.sign true::.decimal n::.rp::t => do
    guard (r == obj)
    guard (n ≤ 9007199254740991)
    return ((n,0),t)
  | .captured obj x _ _,.word r::.dot::.word "substring"::.lp::.word arg::.comma::
      .word "function"::.lp::.rp::.lc::.word "return"::.word y::.dot::.word "substring"::
      .lp::.decimal a::.comma::.decimal b::.rp::.semi::.rc::.lp::.rp::.rp::t => do
    guard (r == x && y == x && arg == obj)
    guard (a ≤ 9007199254740991 && b ≤ 9007199254740991)
    return ((a,b),t)
  | _,_ => none

end JsProof.Test262.StringNestedSpan
