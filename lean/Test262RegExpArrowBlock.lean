import Test262RegExpArrowExpression

/-! Recognize direct returns, straight-line assertions and a chain of
numeric equality tests on the captured counter. Only the true arm is
selected. Reaching assertUnreachable invalidates successful evaluation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow.Parser
open TypedArrayBrands (Tokens Reader)

def statements (count : String) (params : List String) : Nat → Reader Statements
  | _,.rc :: ts => some ([],.rc :: ts)
  | _,.word "return" :: ts => some ([],.word "return" :: ts)
  | n+1,ts => do
    let (stmt,tail) ← statement count params ts
    let (more,tail) ← statements count params n tail
    return (stmt :: more,tail)
  | _,_ => none

def arms (count : String) (params : List String) : Nat → Reader Arms
  | _,.lc :: .word "assertUnreachable" :: .lp :: .rp :: .semi :: .rc :: ts => some ([],ts)
  | n+1,.word "if" :: .lp :: .word name :: .equal _ false :: .decimal k :: .rp :: .lc :: ts => do
    guard (name = count ∧ k ≤ 65536)
    let (body,.rc :: .word "else" :: later) ← statements count params ts.length ts | none
    let (more,tail) ← arms count params n later
    return ((k,body) :: more,tail)
  | _,_ => none

def plan (count : String) (params : List String) (ts : Tokens) : Option (Plan × Tokens) := do
  match ts with
  | .word "if" :: _ =>
    let (choices,.word n :: .question :: .semi :: tail) ← arms count params ts.length ts | none
    guard (n = count)
    return (.casesOf choices,tail)
  | _ =>
    let (body,tail) ← statements count params ts.length ts
    return (.fixed body,tail)

def body (count : String) (params : List String) (ts : Tokens) : Option (Arrow × Tokens) := do
  match ts with
  | .lc :: block =>
    let (p,.word "return" :: ts) ← plan count params block | none
    let (answer,.semi :: .rc :: tail) ← result params ts | none
    return (⟨p,answer⟩,tail)
  | _ =>
    let (answer,tail) ← result params ts
    return (⟨.fixed [],answer⟩,tail)

abbrev Raw := Values.Text × Arrow
def call (count rx : String) : Reader Raw
  | .text s :: .dot :: .word "replace" :: .lp :: .word v :: .comma :: .lp :: ts => do
    guard (rx = v)
    let (params,ts) ← formals ts.length [count] ts
    let (a,.rp :: tail) ← body count params ts | none
    return ((s,a),tail)
  | _ => none

end JsProof.Test262.RegExpArrow.Parser
