import Test262ClassFreshDefinition

/-!
Both sides of an identity comparison can be method calls. The
reader preserves the call site and distinguishes an explicit receiver
for the public method from one supplied to the returned private method.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

namespace Read

def base (ts : Tokens) : Option (Atom × Tokens) := do
  if let some tail := eat (.word "new") ts then
    let (name,tail) ← variableName tail
    if let some rest := eat .dot tail then
      let (key,rest) ← publicName rest
      return (.fresh name (some key),← take [.lp,.rp] rest)
    return (.fresh name none,← take [.lp,.rp] tail)
  let (x,rest) ← variableName ts
  return (.ref x,rest)

def arg (ts : Tokens) : Option (Atom × Tokens) := do
  if let some (v,tail) := literal ts then return (.value v,tail)
  if let some tail := eat .lc ts then
    if let some rest := eat .rc tail then return (.record none,rest)
    let (key,tail) ← publicName tail
    let (d,rest) ← literal (← eat .colon tail)
    return (.record (some (key,d)),← eat .rc rest)
  base ts

def args (ts : Tokens) : Option (List Atom × Tokens) := do
  if let some rest := eat .rp ts then return ([],rest)
  let (a,ts) ← arg ts
  if let some rest := eat .rp ts then return ([a],rest)
  let (b,rest) ← arg (← eat .comma ts)
  return ([a,b],← eat .rp rest)

def post (ts : Tokens) : Option (Post × Tokens) := do
  let some tail := eat .dot ts | return (.none,ts)
  let (key,tail) ← word tail
  if key == "call" then
    let (actual,rest) ← base (← eat .lp tail)
    return (.call actual,← eat .rp rest)
  guard (key == "name" || key == "length")
  return (.read key,tail)

def applied (source : Atom) (key : String) (ts : Tokens) : Option (Call × Tokens) := do
  let (actual,params,tail) ←
    if let some rest := take [.dot,.word "call",.lp] ts then do
      let (actual,rest) ← arg rest
      if let some xs := eat .rp rest then pure (some actual,[],xs)
      else do
        let (a,tail) ← arg (← eat .comma rest)
        pure (some actual,[a],← eat .rp tail)
    else do
      let (params,xs) ← args (← eat .lp ts)
      pure (none,params,xs)
  let (suffix,rest) ← post tail
  return (⟨source,key,actual,params,suffix⟩,rest)

def call (ts : Tokens) : Option (Call × Tokens) := do
  let (obj,ts) ← base ts
  let (key,ts) ← publicName (← eat .dot ts)
  applied obj key ts

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (c,rest) := call ts then return (.invoke c,rest)
  if let some (obj,xs) := base ts then
    if let some tail := eat .dot xs then
      let (key,tail) ← publicName tail
      return (.member obj key,tail)
    if let .ref name := obj then
      if let some tail := take [.lp,.rp] xs then return (.factory name,tail)
  let (a,tail) ← arg ts
  return (.atom a,tail)

def finish (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩::⟨.text _,_⟩::tail := ts then return ← terminate (← eat .rp tail)
  terminate (← eat .rp ts)

def assertion (ts : Tokens) : Option (Cmd × Tokens) := do
  let (name,ts) ← word (← eat .dot ts)
  let ts ← eat .lp ts
  if name == "throws" then
    let (c,rest) ← call (← take [.word "TypeError",.comma,.word "function",.lp,.rp,.lc] ts)
    return (.throws c,← finish (← eat .rc (← terminate rest)))
  guard (name == "sameValue" || name == "notSameValue")
  let (l,rest) ← expr ts
  let (r,rest) ← expr (← eat .comma rest)
  return (.compare (name == "sameValue") l r,← finish rest)

def command (ts : Tokens) : Option (Cmd × Tokens) := do
  if let some (d,rest) := definition ts then return (.declare d,rest)
  if let ⟨.word head,_⟩::tail := ts then
    if head == "var" || head == "let" || head == "const" then
      let (x,tail) ← variableName tail
      let (e,rest) ← expr (← eat .assign tail)
      return (.bind x e,← terminate rest)
    if head == "assert" then return ← assertion tail
  let (c,rest) ← call ts
  return (.action c,← terminate rest)

def commands (rev : List Cmd) : Nat → Tokens → Option (List Cmd)
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, ⟨.semi,_⟩::rest => commands rev n rest
  | n+1, ts => do
    let (cmd,rest) ← command ts
    commands (cmd::rev) n rest

def raw (ts : Tokens) : Option Program := do
  let (f,rest) := match factory ts with
    | some (f,rest) => (some f,rest)
    | none => (none,ts)
  let cmds ← commands [] (rest.length+1) rest
  return ⟨f,cmds⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.raw ts
  if p.valid then some p else none

theorem parsed {ts p} (ok : parse ts = some p) : Read.raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨prog,read,ok⟩ := splitBind ok
  change (if prog.valid then some prog else none) = some p at ok
  split at ok
  · rename_i yes
    cases ok
    exact ⟨read,yes⟩
  · cases ok
end JsProof.Test262.Classes.Fresh
