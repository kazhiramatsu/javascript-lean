import Test262TlaLoops

/-!
Only module items can declare exports. There are no requests or dynamic
imports. Every block must close, including a skipped handler. The two
recursive readers bound recursion by input tokens.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Values

namespace Read

private def branch (read : Reader Code) (ts : Tokens) : Option (Code × Tokens) := do
  let (test,ts) ← expr (← eat "(" ts)
  let (yes,ts) ← block read (← eat ")" ts)
  if let some rest := eat "else" ts then
    let (no,rest) ← block read rest
    return (.branch test yes no,rest)
  return (.branch test yes .empty,ts)

private def attempt (read : Reader Code) (ts : Tokens) : Option (Code × Tokens) := do
  let (code,ts) ← block read ts
  let (binding,handler,ts) ← if let some rest := eat "catch" ts then do
    let (x,rest) ← name (← eat "(" rest)
    let (handler,rest) ← block ordinary (← eat ")" rest)
    pure (some x,handler,rest)
  else pure (none,Code.empty,ts)
  if let some rest := eat "finally" ts then
    let (last,rest) ← block read rest
    return (.attempt code binding handler last,rest)
  guard binding.isSome
  return (.attempt code binding handler .empty,ts)

private def statement : Nat → Tokens → Option (Code × Tokens)
  | 0, _ => none
  | n+1, ts =>
    match ts with
    | .sym "{" :: _ => block (statement n) ts
    | .sym "if" :: rest => branch (statement n) rest
    | .sym "try" :: rest => attempt (statement n) rest
    | .sym "while" :: rest => whileLoop rest
    | .sym "for" :: rest => forLoop rest
    | _ => ordinary ts

def item : Reader Code
  | .sym "export" :: ts => exported ts
  | .sym "function" :: ts => factory ts
  | .sym "var" :: ts => declaration .variable false ts
  | .sym "let" :: ts => declaration .mutable false ts
  | .sym "const" :: ts => declaration .immutable false ts
  | ts => statement ts.length ts

def program : Nat → Tokens → Option Code
  | _, [] => some .empty
  | 0, _ => none
  | n+1, ts => do
    let (a,rest) ← item ts
    return .seq a (← program n rest)

end Read

def parse (ts : Tokens) : Option Program := Read.program ts.length ts

end JsProof.Test262.ModuleAwait
