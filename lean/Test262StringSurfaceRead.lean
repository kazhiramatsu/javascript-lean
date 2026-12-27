import Test262StringSurfaceProbe

/-! Closed scripts with new String, fixed observations, a restricted
for-in and active property probes. Counter observations are local to
their loops. No dynamic use of the counter or loop binding is allowed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSurface
open TypedArrayBrands (Reader Tokens)
abbrev lexAll := StringCreationScan.lexAll

namespace Parser

def build (name : String) : Reader Action := fun ts => do
  let (⟨true,a⟩,.semi :: tail) ← StringCreation.Parser.invocation ts | none
  return (.build name a,tail)

def ordinary (env : Scope) : Reader Action
  | .word "if" :: .lp :: xs => do
    let (a,tail) ← guardTest env xs
    return (a,← diagnostic env tail)
  | .word name :: .gt :: xs => do
    guard (kind env name = some .wrapper)
    build name xs
  | ts => same env ts <|> update env ts <|> catching env ts <|> probe env ts

def statement (env : Scope) : Reader (Scope × Action)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (fresh env name)
    match xs with
    | .decimal 0 :: .semi :: ts => counting env name ts
    | .word "String" :: .dot :: .word "prototype" :: .semi :: ts =>
      return (((name,.saved) :: env,.save name),ts)
    | _ =>
      let (a,tail) ← build name xs
      return (((name,.wrapper) :: env,a),tail)
  | ts => do
    if let some out := loop env ts then return out
    let (a,tail) ← ordinary env ts
    return ((env,a),tail)

def statements (env : Scope) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ((more,a),tail) ← statement env ts
    return a :: (← statements more n tail)

end Parser

def parseAs (helper : Bool) (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.statements [] ts.length (ts.map Lex.Token.kind)
  guard (p.any Action.observation && decide (p.any Action.helper = helper))
  return p

abbrev parse := parseAs false
abbrev check := checkAs false
abbrev Verified := Valid false

theorem verified (ok : check p = true) : Verified p := valid ok

end JsProof.Test262.StringSurface
