import Test262StringSpanCallsRun

/-! Preserve both method names and distinguish a call with no
arguments from a call with an explicit empty string. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringSpanCalls
open TypedArrayBrands (Tokens Reader)
open StringCalls (Method)

abbrev lexAll := RegExpScan.lexAll

def span : String → Option Method
  | "slice" => some (.position (.span .slice))
  | "substring" => some (.position (.span .substring))
  | _ => none

def call (obj x : String) : Reader (Method × Method × Nat × Nat)
  | .word r::.dot::.word outer::.lp::.word arg::.comma::.word "function"::.lp::.rp::t => do
    let .lc::.word "return"::.word y::.dot::.word inner::.lp::.decimal a::.comma::
      .decimal b::t := t | none
    let .rp::.semi::.rc::.lp::.rp::.rp::t := t | none
    guard (r == x && y == x && arg == obj)
    guard (a ≤ 9007199254740991 && b ≤ 9007199254740991)
    return ((← span outer,← span inner,a,b),t)
  | _ => none

def localCall (ts : Tokens) : Option Program := do
  let (.captured obj x n v,.word "if"::.lp::t) ← StringNestedSpan.start ts | none
  let (args,.word "!=="::.text expected::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::.sign false::t) ← call obj x t | none
  let (again,[.rp,.semi,.rc,.word "var",.word z,.semi]) ← call obj x t | none
  guard (args = again)
  guard (StringNestedSpan.localName z && z != obj && z != x)
  let (m,k,a,b) := args
  return ⟨.localCall m k n v a b z,.text expected⟩

end JsProof.Test262.StringSpanCalls
