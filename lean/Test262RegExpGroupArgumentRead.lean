import Test262RegExpGroupArgumentRun
import Test262RegExpCartesian

/-! Preserve ASI only before assert on a new line or at EOF. A formal
may not shadow either top-level variable. The body stores exactly the
second formal and has no return expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpGroupArgument
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (declare declared)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)

abbrev lexAll := RegExpArrowScan.lexAll

def separated : Lex.Tokens → Bool
  | x::y::ts =>
    let ok := match x.kind,y.kind with
      | .rp,.word "assert" => y.line
      | _,_ => true
    ok && separated (y::ts)
  | _ => true

def initialValue : Reader (Option Text)
  | .word "undefined"::ts => some (none,ts)
  | .text value::ts => some (some value,ts)
  | _ => none

def literal (w : String) : Option Text := do
  let ['/',c,'(','.',')','?','/','g'] := bytes w | none
  let s := [c.toNat,40,46,41,63]
  guard ((compile s).isSome)
  return s

def invocation (expected actual : String) : Reader (Text × Text)
  | .text input::.dot::.word "replace"::.lp::.word expr::.comma::
    .word "function"::.lp::.word a::.comma::.word b::.rp::.lc::
    .word lhs::.gt::.word rhs::.semi::.rc::.rp::ts => do
    guard (actual = lhs ∧ b = rhs)
    guard (RegExpCartesian.distinct [] [expected,actual,a,b])
    return ((input,← literal expr),ts)
  | _ => none

def finish (x : Tokens) : Tokens := match x with | .semi :: rest => rest | _ => x

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts && separated ts)
  let .word "var"::.word exp::.gt::xs := ts.map Lex.Token.kind | none
  let (wanted,.semi::.word "var"::.word dst::.semi::xs) ← initialValue xs | none
  let ((s,pattern),xs) ← invocation exp dst xs
  let .word "assert"::.dot::.word "sameValue"::.lp::.word a::.comma::.word b::.rp::xs :=
    finish xs | none
  guard (a = exp ∧ b = dst)
  guard ((finish xs).isEmpty)
  return ⟨exp,dst,s,pattern,wanted⟩

end JsProof.Test262.RegExpGroupArgument
