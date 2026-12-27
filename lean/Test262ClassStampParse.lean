import Test262ClassStampRead

/-!
A throws assertion contains one construction, declaration or method
call. A local binding inside its callback may not shadow an argument
that it reads. A trailing assert(false) is admitted only when evaluation
of the declaration itself is proven abrupt.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

namespace Read

def root (x : String) : Bool := Realm.available x || classId x

def construction (ts : Tokens) : Option (New × Tokens) := do
  let (target,ts) ← word (← eat (.word "new") ts)
  guard (classId target)
  let (arg,rest) ← param (← eat .lp ts)
  return (⟨target,arg⟩,rest)

def call (ts : Tokens) : Option (Call × Tokens) := do
  let (target,ts) ← word ts
  let (key,ts) ← word (← eat .dot ts)
  guard (root target && keyOK key)
  return (⟨target,key⟩,← emptyArgs ts)

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (q,rest) := call ts then return (.call q,rest)
  let (target,ts) ← word ts
  guard (root target)
  if let some rest := eat .dot ts then
    let (key,rest) ← word rest
    guard (keyOK key)
    return (.field target key,rest)
  return (.localRef target,ts)

def assignment (ts : Tokens) : Option (Cmd × Tokens) := do
  let (target,ts) ← localId ts
  let (key,ts) ← word (← eat .dot ts)
  guard (keyOK key)
  let (v,rest) ← literal (← eat .assign ts)
  return (.assign target key v,← terminate rest)

def variableCmd (ts : Tokens) : Option (Cmd × Tokens) := do
  let (name,ts) ← word ts
  let ts ← eat .assign ts
  if let some tail := take [.word "new",.word "Proxy",.lp] ts then
    let (target,tail) ← word tail
    guard (root name && root target)
    return (.wrap name target,← terminate (← take [.comma,.lc,.rc,.rp] tail))
  guard (Realm.available name)
  if let some tail := take [.lc,.rc] ts then return (.emptyObject name,← terminate tail)
  if let some (q,tail) := construction ts then return (.make (some name) q,← terminate tail)
  let (q,tail) ← call ts
  return (.save name q,← terminate tail)

def finish (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩::⟨.text _,_⟩::tail := ts then return ← terminate (← eat .rp tail)
  terminate (← eat .rp ts)

def test (setup : Setup) (ts : Tokens) : Option (Test × Tokens) := do
  if (eat (.word "class") ts).isSome then
    let (d,rest) ← declaration setup ts
    guard d.spec.parent.isNone
    let rest := (eat .semi rest).getD rest
    if let some tail := take [.word "assert",.lp,.word "false"] rest then
      return (.declare d true,← finish tail)
    return (.declare d false,rest)
  if let ⟨.word decl,_⟩ :: rest := ts then
    if decl == "var" || decl == "let" || decl == "const" then
      let (name,rest) ← localId rest
      let (q,rest) ← construction (← eat .assign rest)
      guard (q.argument != some name)
      return (.make q,← terminate rest)
  if let some (q,rest) := construction ts then return (.make q,← terminate rest)
  let (q,rest) ← call ts
  return (.call q,← terminate rest)

def catches (setup : Setup) (ts : Tokens) : Option (Cmd × Tokens) := do
  let (kind,ts) ← word (← eat .lp ts)
  guard (kind == "TypeError" || kind == "Test262Error")
  let (t,rest) ← test setup (← take [.comma,.word "function",.lp,.rp,.lc] ts)
  return (.catches (if kind == "TypeError" then .typeError else .harness) t,
    ← finish (← eat .rc rest))

def array (rev : List Text) : Nat → Read (List Text)
  | _, ⟨.times,_⟩ :: rest => some (rev.reverse,rest)
  | n+1, ⟨.text key,_⟩ :: ts => do
    if let some tail := eat .times ts then return ((key::rev).reverse,tail)
    array (key::rev) n (← eat .comma ts)
  | _, _ => none

def assertion (setup : Setup) (ts : Tokens) : Option (Cmd × Tokens) := do
  if let some tail := eat .lp ts then
    let (target,tail) ← word tail
    guard (classId target)
    let ⟨.text key,_⟩ :: tail ← take [.dot,.word "prototype",.dot,.word "hasOwnProperty",.lp] tail
      | none
    return (.owns target key,← finish (← eat .rp tail))
  let (name,rest) ← word (← eat .dot ts)
  if name == "sameValue" then
    let (input,rest) ← expr (← eat .lp rest)
    let (v,rest) ← literal (← eat .comma rest)
    return (.same input v,← finish rest)
  if name == "throws" then return ← catches setup rest
  guard (name == "compareArray")
  let some log := setup.history | none
  let rest ← take [.lp,.word log,.comma,.bang] rest
  let (keys,rest) ← array [] (rest.length+1) rest
  return (.log keys,← finish rest)

def command (setup : Setup) (ts : Tokens) : Option (Cmd × Tokens) := do
  if let ⟨.word head,_⟩ :: tail := ts then
    if head == "var" || head == "let" || head == "const" then return ← variableCmd tail
    if head == "assert" then return ← assertion setup tail
    if head == "new" then
      let (q,rest) ← construction ts
      return (.make none q,← terminate rest)
  assignment ts

def commands (setup : Setup) (rev : List Cmd) : Nat → Tokens → Option (List Cmd)
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, ⟨.semi,_⟩ :: rest => commands setup rev n rest
  | n+1, ts => do
    let (c,rest) ← command setup ts
    commands setup (c::rev) n rest

def raw (ts : Tokens) : Option Program := do
  let (setup,rest) ← preface ts
  let (decls,rest) ← declarations setup [] (rest.length+1) rest
  let cmds ← commands setup [] (rest.length+1) rest
  return ⟨setup,decls,cmds⟩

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
end JsProof.Test262.Classes.Stamp
