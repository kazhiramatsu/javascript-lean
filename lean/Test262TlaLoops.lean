import Test262TlaDeclaration

/-!
The iterable grammar constructs a fresh singleton array. Keep the loop
head, iterator kind, and the awaited element separate. No source bytes in
the update or loop body are elided when parsing a false guard.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Values

namespace Read

def sequence (read : Reader Code) (terminalBreak : Bool) :
    Nat → Tokens → Option (Code × Tokens)
  | 0, _ => none
  | n+1, ts => do
    if terminalBreak then
      if let some rest := take ["break",";","}"] ts then return (.empty,rest)
    else
      if let some rest := eat "}" ts then return (.empty,rest)
    let (a,tail) ← read ts
    let (b,rest) ← sequence read terminalBreak n tail
    return (.seq a b,rest)

def block (read : Reader Code) (ts : Tokens) : Option (Code × Tokens) := do
  sequence read false (ts.length+1) (← eat "{" ts)

-- The terminal break is part of the loop node. While the grammar
-- permits a throw before it, no path reaches the update or a back edge.
private def body (ts : Tokens) : Option (Code × Tokens) := do
  sequence ordinary true (ts.length+1) (← eat "{" ts)

def whileLoop (ts : Tokens) : Option (Code × Tokens) := do
  let (test,tail) ← expr (← eat "(" ts)
  let (code,rest) ← body (← eat ")" tail)
  return (.loop .empty none test none code,rest)

private def head : Reader LoopHead
  | .sym "var" :: ts => do
    let (x,ts) ← name ts
    return (.variable x,ts)
  | .sym "let" :: ts | .sym "const" :: ts => do
    let (x,ts) ← name ts
    return (.lexical x,ts)
  | ts => do
    let (x,ts) ← name ts
    guard (x != "async")
    return (.ref x,ts)

private def each (asynchronous : Bool) (ts : Tokens) : Option (Code × Tokens) := do
  let (target,tail) ← head ts
  let .sym op :: .sym "[" :: tail := tail | none
  guard (op == "of" || (op == "in" && !asynchronous))
  let k := if asynchronous then Iteration.asynchronous
    else if op == "in" then Iteration.keys else Iteration.values
  let (source,tail) ← expr tail
  let (code,rest) ← body (← take ["]",")"] tail)
  return (.each k target source code,rest)

private def init : Tokens → Option (Code × Option String × Tokens)
  | .sym "var" :: ts => do
    let (x,ts) ← name ts
    return (.declare .variable x .absent,none,ts)
  | .sym "let" :: ts => do
    let (x,ts) ← name ts
    return (.empty,some x,ts)
  | ts => do
    let (e,ts) ← expr ts
    guard e.awaits
    return (.eval .ignore e,none,ts)

private def classic (ts : Tokens) : Option (Code × Tokens) := do
  let (first,binding,tail) ← init ts
  let (test,tail) ← expr (← eat ";" tail)
  let (update,tail) ← expr (← eat ";" tail)
  let (code,rest) ← body (← eat ")" tail)
  return (.loop first binding test (some update) code,rest)

def forLoop : Reader Code
  | .sym "await" :: .sym "(" :: ts => each true ts
  | .sym "(" :: ts => each false ts <|> classic ts
  | _ => none

end Read

end JsProof.Test262.ModuleAwait
