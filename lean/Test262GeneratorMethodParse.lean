import Test262GeneratorMethodRead

/-!
Read the entire driver including all assertions and re-entrant
next calls. A duplicate Script binding or non-generator-only file
does not reach the proof. Effective mode is checked separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

namespace Read

def projection : Reader Projection
  | ⟨.dot,_⟩::⟨.word "value",_⟩::ts => some (.value,ts)
  | ⟨.dot,_⟩::⟨.word "done",_⟩::ts => some (.done,ts)
  | _ => none

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some rest := take [.word "typeof"] ts then
    let (x,rest) ← name rest
    return (.resultType x,rest)
  if let some rest := take [.word "Object",.dot,.word "prototype"] ts then return (.root,rest)
  if let some rest := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    let (x,rest) ← name rest
    return (.proto x,← take [.rp] rest)
  if let some (n,tail) := request ts then
    let (key,tail) ← projection tail
    return (.direct n key,tail)
  if let some (x,tail) := name ts then
    if let some (key,tail) := projection tail then return (.project x key,tail)
  let (v,tail) ← input ts
  return (.input v,tail)

def close (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩::⟨.str _,_⟩::rest := ts then return ← endStmt (← take [.rp] rest)
  endStmt (← take [.rp] ts)

def assertion (ts : Tokens) : Option (Command × Tokens) := do
  let ts ← take [.word "assert"] ts
  if let some tail := take [.dot,.word "sameValue",.lp] ts then
    let (a,tail) ← term tail
    let (b,tail) ← term (← take [.comma] tail)
    return (.same a b,← close tail)
  if let some tail := take [.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] ts then
    let (n,tail) ← request tail
    return (.throws n,← close (← take [.rc] (← endStmt tail)))
  let (x,ts) ← name (← take [.lp,.word "Object",.dot,.word "prototype",.dot,
    .word "hasOwnProperty",.dot,.word "call",.lp] ts)
  let ⟨.str k,_⟩::ts ← take [.comma] ts | none
  let p ← if k = units "value" then some Projection.value
    else if k = units "done" then some .done else none
  return (.own x p,← close (← take [.rp] ts))

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some r := definition ts then return r
  if let some r := assertion ts then return r
  binding ts

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,⟨.semi,_⟩::ts => commands n ts
  | n+1,ts => do
    let (c,tail) ← command ts
    return c :: (← commands n tail)
end Read

def Command.bindings : Command → List String
  | .reserve xs => xs
  | .define x _ | .set true x _ => [x]
  | _ => []

def Command.isDefinition : Command → Bool
  | .define .. => true
  | _ => false

def Program.valid (p : Program) : Bool :=
  p.commands.any Command.isDefinition && Read.distinct (p.commands.flatMap Command.bindings)

def parse (ts : Tokens) : Option Program := do
  let p : Program := ⟨← Read.commands 64 ts⟩
  guard p.valid
  return p

theorem parsed {ts p} (ok : parse ts = some p) : p.valid = true := by
  rw [parse] at ok
  obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,test,ok⟩ := Defaults.splitBind ok
  cases ok; exact allowed test
end JsProof.Test262.GeneratorMethod
