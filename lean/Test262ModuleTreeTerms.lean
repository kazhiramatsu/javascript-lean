import Test262ModuleTreeSyntax

/-!
Restricted module body grammar. Observe temporal dead zones only
through the corresponding assertion. A syntactically unreachable await
still changes HasTLA, even when its promise is never constructed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

namespace Read
open ModuleAsync.Read (take name literal)

def next : Tokens → Option Tokens := ModuleLive.Parse.terminate

def optionalMessage (ts : Tokens) : Tokens :=
  match ts with
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest
  | _ => ts

def close (ts : Tokens) : Option Tokens := do
  next (← take [.rp] (optionalMessage ts))

def operand : Reader Input
  | ⟨.word "Promise",_⟩ :: ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: ⟨.lp,_⟩ :: tail => do
    let (v,t) ← literal tail
    let rest ← take [.rp] t
    if key == "resolve" then return (.resolved v,rest)
    guard (key == "reject")
    return (.rejected v,rest)
  | ts => do
    if let some (v,t) := literal ts then return (.value v,t)
    let (x,t) ← name ts
    return (.variable x,t)

-- A rejection is observable through an exported native Promise. The
-- consumer may await it under a catch rather than fail the importer.
def publish (x : String) (ts : Tokens) : Option (Instr × Tokens) := do
  let waits := take [.word "await"] ts
  let (v,t) ← operand (waits.getD ts)
  return (.publish x waits.isSome v,← next t)

def declaration : Reader Instr
  | ⟨.word "default",_⟩ :: ts => publish internal ts
  | ⟨.word "const",_⟩ :: ⟨.lc,_⟩ :: ts => do
    let (x,t) ← name ts
    let t ← take [.rc,.eq,.word "globalThis"] t
    return (.capture x,← next t)
  | ⟨.word "const",_⟩ :: ts => do
    let (x,t) ← name ts
    publish x (← take [.eq] t)
  | _ => none

def sameValue (ts : Tokens) : Option (Instr × Tokens) := do
  let ts ← take [.dot,.word "sameValue",.lp] ts
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    let (x,t) ← name t
    let t ← take [.rp,.comma,.word "Promise",.dot,.word "prototype"] t
    return (.expect (.prototype x),← close t)
  let waits := take [.word "await"] ts
  let (x,t) ← name (waits.getD ts)
  let (v,t) ← literal (← take [.comma] t)
  let code := if waits.isSome then Instr.awaited x v else .expect (.value x v)
  return (code,← close t)

def assertion (ts : Tokens) : Option (Instr × Tokens) := do
  if let some tail := take [.lp] ts then
    let (x,t) ← name tail
    let t ← take [.word "instanceof",.word "Promise"] t
    return (.expect (.instanceOf x),← close t)
  if let some tail := take [.dot,.word "throws",.lp,.word "ReferenceError",.comma,
      .word "function",.lp,.rp,.lc] ts then
    let (x,t) ← name tail
    let t ← take [.semi,.rc] t
    return (.expect (.temporal x),← close t)
  sameValue ts

def reaction (ts : Tokens) : Option (Instr × Tokens) := do
  let t ← take [.dot,.word "resolve",.lp,.rp] ts
  let t ← ModuleJobs.Read.arrow t
  if let some tail := take [.lc,.word "assert"] t then
    let (.expect (.value x v),t) ← sameValue tail | none
    let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp] t
    return (.later x v,← next t)
  let (x,t) ← name t
  let (v,t) ← literal (← take [.eq] t)
  return (.change x v,← next (← take [.rp] t))

def handler (ts : Tokens) : Option (Instr × Tokens) := do
  let (x,t) ← name (← take [.lc,.word "await"] ts)
  let (localName,t) ← name (← take [.semi,.rc,.word "catch",.lp] t)
  let (target,t) ← name (← take [.rp,.lc] t)
  guard (localName != target)
  let t ← take [.eq,.word localName,.semi,.rc] t
  return (.handle x target,t)

def item : Reader Instr
  | ⟨.word "var",_⟩ :: ts => do
    let (x,t) ← name ts
    if let some rhs := take [.eq] t then
      let (v,t) ← literal rhs
      return (.declare x (some v),← next t)
    return (.declare x none,← next t)
  | ⟨.word "globalThis",_⟩ :: ⟨.dot,_⟩ :: ts => do
    let (x,t) ← name ts
    let (v,t) ← literal (← take [.eq] t)
    return (.global x v,← next t)
  | ⟨.word "await",_⟩ :: ts => do
    let (v,t) ← operand ts
    return (.suspend v,← next t)
  | ⟨.word "if",_⟩ :: ts => do
    let t ← take [.lp,.word "false",.rp,.lc,.word "await"] ts
    let (.rejected v,t) ← operand t | none
    return (.unreachable v,← take [.semi,.rc] t)
  | ⟨.word "assert",_⟩ :: ts => assertion ts
  | ⟨.word "export",_⟩ :: ts => declaration ts
  | ⟨.word "try",_⟩ :: ts => handler ts
  | ⟨.word "Promise",_⟩ :: ts => reaction ts
  | ⟨.word "$DONE",_⟩ :: ts => do return (.done,← next (← take [.lp,.rp] ts))
  | _ => none

end Read

end JsProof.Test262.ModuleTree
