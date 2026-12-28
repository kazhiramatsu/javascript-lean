import Test262RegExpCellRun
import Test262GlobalNames

/-! Parse complete calls on inline receivers or the declared var.
Every literal must compile. Arguments and diagnostics are primitive
strings. Only nonnegative exact integer cursor positions are read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpCell.Parser
open RegExpNameScan (Tokens Reader)
open RegExpSetSite (Language Literal expectation finish)
variable {α : Type}

def source (m : Language α) : Reader Literal
  | .literal s f :: tail => do
    guard (m.compile s f).isSome
    return (⟨s,f⟩,tail)
  | _ => none

def receiver (m : Language α) (held : Option String) : Reader (Option Literal)
  | .word name :: xs => do
    guard (held = some name)
    return (none,xs)
  | xs => do
    let (x,tail) ← source m xs
    return (some x,tail)

def query (direct : Bool) : Reader Query
  | .word "test" :: .lp :: .text s :: .rp :: xs => do
    let (b,tail) ← expectation direct xs
    return (.test s b,tail)
  | .word "exec" :: .lp :: .text s :: .rp :: .comma :: .word "null" :: xs => do
    guard (!direct)
    return (.miss s,← finish xs)
  | .word "lastIndex" :: .comma :: .decimal n :: xs => do
    guard (!direct ∧ n ≤ 2^53)
    return (.index n,← finish xs)
  | _ => none

def invoke (m : Language α) (held : Option String) (direct : Bool) (ts : Tokens) :
    Option (Command × Tokens) := do
  let (x,.dot :: xs) ← receiver m held ts | none
  let (q,tail) ← query direct xs
  return (.inspect x q,tail)

def assignment (m : Language α) (ts : Tokens) : Option (Command × Tokens) := do
  let (x,.semi :: xs) ← source m ts | none
  return (.assign x,xs)

def command (m : Language α) (held : Option String) : Reader Command
  | .word "assert" :: .lp :: xs => invoke m held true xs
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => invoke m held false xs
  | .word name :: .dot :: .word "lastIndex" :: .gt :: .decimal n :: .semi :: xs => do
    guard (held = some name ∧ n ≤ 2^53)
    return (.position n,xs)
  | .word name :: .gt :: xs => do
    guard (held = some name)
    assignment m xs
  | _ => none

end JsProof.Test262.RegExpCell.Parser
