import Test262ClassBindingsMembers

/-!
Only the expected error constructor and the actual evaluated reference
are admitted. Whole-script parsing includes every assertion, alias,
outer assignment and call. Optional assertion descriptions are literals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

namespace Read
open Classes (eat literal)

def close (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩::⟨.text _,_⟩::tail := ts then return ← take [.rp,.semi] tail
  take [.rp,.semi] ts

def path (ts : Tokens) : Option (Path × Tokens) := do
  let (x,ts) ← name ts
  if let some tail := take [.dot,.word "prototype",.dot] ts then
    let (k,tail) ← key tail
    return (.member x k,tail)
  return (.binding x,ts)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some (v,tail) := literal ts then return (.scalar v,tail)
  let (source,ts) ← path ts
  if let some tail := take [.lp,.rp] ts then return (.invoke source,tail)
  let .binding x := source | none
  return (.read x,ts)

def query (ts : Tokens) : Option (Query × Tokens) := do
  let marker := eat (.word "typeof") ts
  let (t,ts) ← term (marker.getD ts)
  return (⟨marker.isSome,t⟩,ts)

def post (ts : Tokens) : Option (Post × Tokens) := do
  if let some tail := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (a,tail) ← query tail
    let (b,tail) ← query (← eat .comma tail)
    return (.same a b,← close tail)
  if let some tail := take
      [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] ts then
    let (source,tail) ← path tail
    return (.throws source,← close tail)
  if let some tail := eat (.word "var") ts then
    let (x,tail) ← name tail
    let (t,tail) ← term (← eat .assign tail)
    return (.alias x t,← eat .semi tail)
  let (source,ts) ← path ts
  if let some rest := take [.lp,.rp,.semi] ts then return (.call source,rest)
  let .binding x := source | none
  let (v,ts) ← literal (← eat .assign ts)
  return (.write x v,← eat .semi ts)

def posts : Nat → Tokens → Option (List Post)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (m,ts) ← post ts
    return m :: (← posts n ts)

def handler (ts : Tokens) : Option (Rescue × Tokens) := do
  let (c,ts) ← name (← take [.rc,.word "catch",.lp] ts)
  let (x,ts) ← name (← take [.rp,.lc] ts)
  guard (x != c)
  return (⟨c,x⟩,← take [.assign,.word c,.semi,.rc] ts)

def definition (ts : Tokens) : Option Definition := do
  let (before,ts) ← prelude 12 ts
  let protectedClass := take [.word "try",.lc] ts
  let (f,ts) ← form (protectedClass.getD ts)
  let ((h,elements),ts) ← classTail f ts
  if protectedClass.isSome then
    let .declared _ := f | none
    let (rescue,rest) ← handler ts
    return ⟨before,f,h,elements,some rescue,← posts 20 rest⟩
  return ⟨before,f,h,elements,none,← posts 20 ts⟩

def wrapper (ts : Tokens) : Option (Wrapper × Tokens) := do
  if let some tail := eat .lp ts then return (.grouped,tail)
  if let some tail := eat (.word "var") ts then
    let (x,tail) ← name tail
    return (.assigned x,← take [.assign,.lp] tail)
  return (.declaration,ts)

def early (ts : Tokens) : Option EarlyRead := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (w,ts) ← wrapper ts
  let (x,ts) ← name (← eat (.word "class") ts)
  let (y,ts) ← name (← eat (.word "extends") ts)
  let ts ← take [.lc,.rc] ts
  let ts ← match w with
    | .declaration => some ((eat .semi ts).getD ts)
    | _ => take [.rp,.semi] ts
  let [] ← close (← eat .rc ts) | none
  return ⟨w,x,y⟩

end Read

def raw (ts : Tokens) : Option Program :=
  (Read.early ts).map Program.early <|> (Read.definition ts).map Program.definition
end JsProof.Test262.ClassBindings
