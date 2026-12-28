import Test262IfChoiceCheck
import Test262TryLoopLex

/-!
Single-token comparisons, strict source restrictions for return, throw and postfix increment, and fixed unresolvable identifiers. The grammar permits function invocation only with the actual parentheses present. The expression of a discarded anonymous body is a string literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IfChoice
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take start tight finish textToken numberToken)
open ParameterScope.Read (literal)
open TryLoop (Reader)
open ForInGuard (ne)
def lex := TryLoop.lex

def body (ts : Tokens) : Option (Body × Tokens) := do
  if let some tail := start "return" ts then
    let (v,tail) ← literal tail
    pure (.give v,← finish tail)
  else if let some tail := start "throw" ts then
    let (v,tail) ← literal tail
    pure (.raise v,← finish tail)
  else
    let (v,tail) ← textToken ts
    pure (.discard (.text v),← finish tail)

def functionExpr (grouped : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let ts ← if grouped then take [.lp] ts else pure ts
  let ts ← take [.word "function"] ts
  let named := take [.word "__func"] ts
  let (b,ts) ← body (← take [.lp,.rp,.lc] (named.getD ts))
  let ts ← take [.rc] ts
  if grouped then pure (.closure named.isSome true b,← take [.rp,.lp,.rp] ts)
  else if let some tail := take [.lp,.rp] ts then pure (.closure named.isSome true b,tail)
  else pure (.closure named.isSome false b,ts)

def wrapper : Reader Wrapper
  | ⟨.word "Number",_⟩::ts => some (.number,ts)
  | ⟨.word "String",_⟩::ts => some (.string,ts)
  | ⟨.word "Boolean",_⟩::ts => some (.boolean,ts)
  | _ => none

def atom (ts : Tokens) : Option (Expr × Tokens) := do
  if let some tail := take [.word "new"] ts then
    let (w,tail) ← wrapper tail
    let (x,tail) ← literal (← take [.lp] tail)
    guard (w.convert x).isSome
    pure (.construct w x,← take [.rp] tail)
  else
    let (v,tail) ← literal ts
    pure (.literal v,tail)

def test (catching : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some tail := take [.bang,.lp] ts then
    let (e,tail) ← atom tail
    pure (.negate e,← take [.rp] tail)
  else if let some tail := take [.word "c"] ts then
    let tail ← take [.word "!="] tail <|> take [ne] tail
    let (n,tail) ← numberToken tail
    pure (.countNe n,tail)
  else if let some tail := take [.word "e",ne] ts then
    guard catching
    let (v,tail) ← literal tail
    pure (.caughtNe v,tail)
  else atom ts <|> functionExpr false ts <|> functionExpr true ts

def failure (catching : Bool) (ts : Tokens) : Option Tokens := do
  let head ← start "throw" ts
  let (_,tail) ← textToken (← take [.word "new",.word "Test262Error",.lp] head)
  let tail ← if let some more := take [.plus,.word "e"] tail then do
      guard catching
      pure more
    else pure tail
  finish (← take [.rp] tail)

def leaf (catching : Bool) (ts : Tokens) : Option (Leaf × Tokens) := do
  if let some tail := take [.semi] ts then pure (.empty,tail)
  else if let some tail := failure catching ts then pure (.fail,tail)
  else if let some tail := take [.word "var",.word "c",.eq] ts then
    let (n,tail) ← numberToken tail
    pure (.declare n,← take [.semi] tail)
  else if let some tail := take [.word "c",.eq] ts then
    let (n,tail) ← numberToken tail
    pure (.assign n,← take [.semi] tail)
  else if let some tail := take [.word "c"] ts then
    pure (.increment,← take [.increment,.semi] (← tight tail))
  else if let some tail := take [.word "__func",.eq,.word "__func"] ts then
    pure (.unbound,← finish tail)
  else if let some tail := take [.word "abracadabra"] ts then pure (.unbound,← finish tail)
  else if let some tail := take [.word "blablachat"] ts then pure (.unbound,← finish tail)
  else
    let (e,ts) ← functionExpr true ts
    pure (.expression e,← finish ts)

end JsProof.Test262.IfChoice
