import Test262StringPatternSearchRun
import Test262StringPatternSyntax

/-! The failure expression is parsed completely, including repeated
calls in its diagnostic. It is unreachable precisely when the guard's
two independently computed Number operands are strictly equal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.StringPatternSearch
open TypedArrayBrands (Tokens Reader)
open StringPattern StringPattern.Parser

abbrev lexAll := RegExpScan.lexAll

def rhs (s : Scope) : Reader Operand
  | .decimal n::xs => if n ≤ 65535 then some (.fixed (.ofNat n),xs) else none
  | .sign true::.decimal 1::xs => some (.fixed (.ofInt (-1)),xs)
  | t => do
    guard s.name.isSome
    let (p,t) ← StringPattern.Parser.invoked .search s t
    return (.search p,t)

def failure (s : Scope) : Tokens → Option Tokens
  | .lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::t => do
    let xs ← match t with
      | .sign false::t => (StringPattern.Parser.invoked .search s t).map Prod.snd
      | _ => some t
    let .rp::.semi::.rc::rest := xs | none
    return rest
  | _ => none

def one (s : Scope) : Reader Row
  | .word "if"::.lp::ts => do
    let (p,.word "!=="::t) ← StringPattern.Parser.invoked .search s ts | none
    let (operand,.rp::t) ← rhs s t | none
    return (⟨p,operand⟩,← failure s t)
  | _ => none

def rows (s : Scope) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,ts => do
    let (r,t) ← one s ts
    return r::(← rows s k t)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let (hoist,t) ← hoisted ts
  match t with
  | .word "if"::.lp::expr =>
    let ((text,k),_) ← subject expr
    let (r,[]) ← one {hoist} t | none
    return ⟨⟨text,k,none⟩,[r]⟩
  | _ =>
    let ((env,p),t) ← declarations hoist t
    guard (!t.isEmpty)
    return ⟨p,← rows env 20 t⟩

def parse (ts : Lex.Tokens) : Option Program :=
  if restricted ts then read (ts.map Lex.Token.kind) else none

end JsProof.Test262.StringPatternSearch
