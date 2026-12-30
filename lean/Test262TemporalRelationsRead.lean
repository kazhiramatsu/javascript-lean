import Test262TemporalRelationsReadValue

/-!
An omitted semicolon is admitted only at end of input or before
a new assertion separated by a line terminator. Only positive zero
can match the zero returned by compare under SameValue.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (Reader take word string family)
open GeneratorMeta (V ascii key)

namespace Parser

def finish (ts : Tokens) : Option Tokens := do
  let t ← if let some u := take [.comma] ts then do
      let (_,v) ← string u
      pure v
    else pure ts
  let t ← take [.rp] t
  if let some u := take [.semi] t then return u
  match t with
  | [] => return []
  | ⟨.js (.word "assert"),true⟩::_ => return t
  | _ => none

def sign : Reader Int
  | ⟨.js (.number 0),_⟩::t => some (0,t)
  | ⟨.js (.number 1),_⟩::t => some (1,t)
  | ⟨.js .minus,_⟩::⟨.js (.number 1),_⟩::t => some (-1,t)
  | _ => none

def compareRow (f : Family) (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take [.word "Temporal",.dot,.word f.name,.dot,.word "compare",.lp] (← sameValue ts)
  let (a,t) ← operand f t
  let (b,t) ← operand f (← take [.comma] t)
  let (k,t) ← sign (← take [.rp,.comma] t)
  return (⟨a,b,.sign k⟩,← finish t)

def equalRow (f : Family) (ts : Tokens) : Option (Query × Tokens) := do
  let (expect,t) ← if let some t := sameValue ts then pure (none,t) else do
    let t ← take [.word "assert",.lp] ts
    if let some u := take [.bang] t then pure (some false,u) else pure (some true,t)
  let (a,t) ← operand f t
  let (b,t) ← operand f (← take [.dot,.word "equals",.lp] t)
  let t ← take [.rp] t
  if let some v := expect then return (⟨a,b,.flag v⟩,← finish t)
  let (flag,t) ← word (← take [.comma] t)
  guard (flag = "true" ∨ flag = "false")
  return (⟨a,b,.flag (flag == "true")⟩,← finish t)

def rows (read : Reader Query) : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← read ts
    return q :: (← rows read n t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let ((w,f,ds),t) ← Parser.prelude ts
  if let some qs := Parser.rows (Parser.compareRow f) 40 t then
    return ⟨⟨f,.compare⟩,w,ds,qs⟩
  let qs ← Parser.rows (Parser.equalRow f) 40 t
  return ⟨⟨f,.equal⟩,w,ds,qs⟩

end JsProof.Test262.TemporalRelations
