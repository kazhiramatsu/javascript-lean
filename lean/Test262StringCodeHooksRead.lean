import Test262StringCodeHooksTerms

/-! Each row binds exactly one ordinary object. The accessible
conversion hooks have no parameters, external captures or other writes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.StringCodeHooks
open TypedArrayBrands (Reader Tokens)
open StringCodeAlias (safe)
open Parser (kinds comparison shifting guardTail)

abbrev lexAll := StringCodeScan.lexAll

def action (guarded : Bool) (name : String) (ts : Tokens) : Option (Action × Tokens) := do
  if !guarded then return ← comparison false name ts
  if let .word "if"::_ := ts then
    let (a,t) ← comparison true name ts
    return (a,← guardTail name t)
  shifting name ts

def statement (guarded : Bool) : Reader Row
  | .word "var"::.word name::.gt::.lc::t => do
    guard (safe name)
    let (fields,.semi::t) ← StringSplitOrder.Parser.entries [] 4 t | none
    let (a,t) ← action guarded name t
    return (⟨name,fields,a⟩,t)
  | _ => none

def row : Reader Row
  | .word "try"::.lc::t => statement true t
  | t => statement false t

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,tail) ← row t
    return r :: (← program n tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringCodes.restricted ts && !ts.isEmpty)
  program 16 (kinds ts)

end JsProof.Test262.StringCodeHooks
