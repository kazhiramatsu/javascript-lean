import Test262StringRawTerms

/-! Every bare assignment must target an earlier var. A stored return
value must be inspected immediately, using the identical name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.StringRaw
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open Parser (fresh receiver invocation)

abbrev lexAll := RegExpScan.lexAll

def saved (env : Scope) (name : String) : Reader Statement := fun ts => do
  let (c,.semi::.word "assert"::.dot::.word "sameValue"::.lp::.word used::.comma::.text s::t) ←
    invocation env ts | none
  guard (used = name)
  return (.save name c s,← StringCodes.endAssert t)

def declared (env : Scope) (name : String) : Reader Statement
  | .word "String"::.dot::.word "raw"::t =>
    saved env name (.word "String"::.dot::.word "raw"::t)
  | t => do
    let (v,.semi::t) ← receiver env t | none
    return (.bind name v,t)

def row (env : Scope) : Reader (Statement × Scope)
  | .word "var"::.word name::.gt::t => do
    guard (fresh env name)
    let (s,t) ← declared env name t
    return ((s,env.bind name false),t)
  | .word name::.gt::t => do
    guard (env.values.contains name)
    let (s,t) ← saved env name t
    return ((s,env),t)
  | t => do
    let ((c,want),t) ← Parser.assertion env t
    return ((.check c want,env),t)

def program (env : Scope) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ((s,next),tail) ← row env ts
    return s :: (← program next n tail)

def observes : Statement → Bool
  | .bind .. => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringCodes.restricted ts)
  let p ← program {} 28 (ts.map Lex.Token.kind)
  guard (p.any observes)
  return p

end JsProof.Test262.StringRaw
