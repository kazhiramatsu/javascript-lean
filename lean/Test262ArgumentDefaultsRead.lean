import Test262ArgumentDefaultsSyntax

/-!
The concrete Script reader keeps the invocation path, generator resumption,
outer counter, every operand and every expected value. Only a message
literal in the final argument position of an assertion is discarded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

namespace Read
open Defaults.Read (take name star beginCheck close)

def literal : Reader Lit
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.word "NaN",_⟩ :: ts => some (.nan,ts)
  | ⟨.minus,_⟩ :: ⟨.number n,_⟩ :: ts => some (.whole true n,ts)
  | ⟨.number n,_⟩ :: ts => some (.whole false n,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | _ => none

def argument : Reader KeyRef
  | ⟨.word "arguments",_⟩ :: ⟨.lb,_⟩ :: ⟨.number i,_⟩ :: ⟨.rb,_⟩ :: ts =>
    if i < 8 then some (.index i,ts) else none
  | ⟨.word "arguments",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ts =>
    some (.size,ts)
  | _ => none

def initial (ts : Tokens) : Option (Init × Tokens) := do
  if let some (v,tail) := literal ts then return (.literal v,tail)
  let (k,tail) ← argument ts
  return (.argument k,tail)

def formal (ts : Tokens) : Option (Formal × Tokens) := do
  let (x,rest) ← name ts
  if let some tail := take [.eq] rest then
    let (init,tail) ← initial tail
    return (⟨x,some init⟩,tail)
  return (⟨x,none⟩,rest)

def operand (ts : Tokens) : Option (Access × Tokens) := do
  if let some (k,tail) := argument ts then return (.argument k,tail)
  let (x,tail) ← name ts
  return (.localRef x,tail)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some rest := beginCheck ts then
    let (lhs,rest) ← operand rest
    let (v,tail) ← literal (← take [.comma] rest)
    return (.check lhs v,← close tail)
  let (lhs,rest) ← operand ts
  let (v,tail) ← literal (← take [.eq] rest)
  return (.set lhs v,← take [.semi] tail)

def commands (counter : String) : Nat → Reader (List Command)
  | 0,_ => none
  | fuel+1,ts => do
    if let some tail := take [.word counter,.eq,.word counter,.plus,.number 1,.semi,.rc] ts then
      return ([],tail)
    let (cmd,rest) ← command ts
    let (more,tail) ← commands counter fuel rest
    return (cmd::more,tail)

def object (ts : Tokens) : Option (Target × Tokens) := do
  let (x,ts) ← name (← take [.word "var"] ts)
  let (gen,ts) := star (← take [.eq,.lc] ts)
  let (k,ts) ← name ts
  return (⟨⟨x,.method true gen k⟩,true,true⟩,ts)

def target (ts : Tokens) : Option (Target × Tokens) := do
  if let some found := object ts then return found
  let ((c,assigned),ts) ← Defaults.Read.callee ts
  guard (Realm.scriptIdentifier c.name)
  guard (c.site != .arrow)
  return (⟨c,false,assigned⟩,ts)

def raw (ts : Tokens) : Option Program := do
  let (ctr,ts) ← name (← take [.word "var"] ts)
  let (t,ts) ← target (← take [.eq,.number 0,.semi] ts)
  let (ps,ts) ← Defaults.Read.items formal 12 (← take [.lp] ts)
  let (cmds,ts) ← commands ctr 24 (← take [.lc] ts)
  let ts ← if t.method then take [.rc] ts else some ts
  let ts ← if t.assigned then take [.semi] ts else some ts
  let (args,ts) ← Defaults.Read.items literal 16 (← take [.lp] (← take t.callee.path ts))
  let next := take [.dot,.word "next",.lp,.rp] ts
  let ts ← beginCheck (← take [.semi] (next.getD ts))
  let ⟨.number expected,_⟩ :: tail ← take [.word ctr,.comma] ts | none
  let [] ← close tail | none
  return ⟨ctr,t,ps,cmds,args,next.isSome,expected⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.raw ts
  if p.valid then return p
  none

theorem parsed {ts p} (ok : parse ts = some p) : Read.raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨r,seen,ok⟩ := Defaults.splitBind ok
  change (if r.valid then some r else none) = some p at ok
  split at ok
  · rename_i good
    cases ok
    exact ⟨seen,good⟩
  · cases ok
end JsProof.Test262.ArgumentDefaults
