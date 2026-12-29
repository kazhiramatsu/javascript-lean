import Test262StringCodeUnitsRun

/-! Read the whole comparison, including the diagnostic projection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000

namespace JsProof.Test262.StringCodeUnits
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)

abbrev lexAll := RegExpScan.lexAll

def projection (env : Scope) : Reader (StringCodes.Call × Nat) := fun ts => do
  let (c,.dot::.word "charCodeAt"::.lp::.decimal i::.rp::t) ←
    StringCodes.invocation env ts | none
  guard (i ≤ 9007199254740991)
  return ((c,i),t)

def assertion (env : Scope) : Reader Row
  | .word "if"::.lp::t => do
    let ((c,i),.word "!=="::t) ← projection env t | none
    let (d,.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::
        .lp::.text _::.sign false::.lp::t) ← BoxedMethod.Parser.literal t | none
    let (_,.rp::.rp::.semi::.rc::t) ← projection env t | none
    return (⟨c,i,d⟩,t)
  | _ => none

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← assertion {} t
    return r :: (← program n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringCodes.restricted ts && !ts.isEmpty)
  program 20 (ts.map Lex.Token.kind)

end JsProof.Test262.StringCodeUnits
