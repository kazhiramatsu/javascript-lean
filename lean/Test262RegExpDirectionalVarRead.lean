import Test262RegExpDirectionalVarRun
import Test262StringPatternSyntax

/-! Only initialized bindings can appear as receivers. Track their
literal kind. Reject shadowing, duplicate declarations, aliases,
external writes, dynamic patterns and unrelated call targets. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpDirectionalVar
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpIterator (globalId)
open StringBoundGlobal (place Placed placed)
open RegExpDirectional (Literal Frame Expected)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens Reader)
open RegExpDirectional (literal entries endAssert)

abbrev Scope := List (String × Bool)

def bound (scope : Scope) (id : String) := (scope.find? fun p => p.1 == id).map Prod.snd

def value : Reader Init
  | .text s::.semi::t => some (.input s,t)
  | .word regex::.semi::t => do return (.pattern (← literal regex),t)
  | _ => none

def test (scope : Scope) : Reader (String × Action)
  | .word id::.dot::.word "match"::.lp::.word regex::.rp::.comma::t => do
    guard (bound scope id = some false)
    return ((id,.matching (← literal regex)),t)
  | .word id::.dot::.word "exec"::.lp::.text s::.rp::.comma::t => do
    guard (bound scope id = some true)
    return ((id,.exec s),t)
  | _ => none

def assertion (scope : Scope) : Reader Step
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    let ((id,a),.lb::t) ← test scope t | none
    let (xs,t) ← entries t
    return (.test id a (.array xs),← endAssert t)
  | .word "assert"::.dot::.word "sameValue"::.lp::t => do
    let ((id,a),.word "null"::t) ← test scope t | none
    return (.test id a .null,← endAssert t)
  | _ => none

def actions : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | n+1,scope,.word "var"::.word id::.gt::t => do
    guard (StringPattern.Parser.safe id && (bound scope id).isNone)
    let (rhs,u) ← value t
    let regex := match rhs with | .input _ => false | .pattern _ => true
    return .init id rhs :: (← actions n ((id,regex)::scope) u)
  | n+1,scope,t => do
    let (step,u) ← assertion scope t
    return step :: (← actions n scope u)
  | 0,_,_ => none

def parse (ts : Lex.Tokens) := actions ts.length [] (ts.map Lex.Token.kind)
abbrev lexAll := RegExpScan.lexAll

end JsProof.Test262.RegExpDirectionalVar
