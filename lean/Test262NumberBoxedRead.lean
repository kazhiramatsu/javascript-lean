import Test262NumberBoxedRun
import Test262NumberHooksRead

/-!
Every input is a fresh constructor expression or a checked binding named in the assertion immediately following it. The array branch admits two to eight small integral entries and excludes the special single-argument constructor. Statement boundaries, assertion messages and restricted line breaks use the shared Number reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberBoxed
open JsProof.Values JsProof.Objects
open NumberHooks (V)

open JsProof.Test262.Runtime (Tokens)
open NumberHooks.Read (Parser same declare)
open BufferSlots.Read (take finish)

namespace Read

def argument : Parser Arg
  | ⟨.number 0,_⟩::ts => some (.zero,ts)
  | ⟨.word "NaN",_⟩::ts => some (.nan,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::ts => some (.undef,ts)
  | ⟨.word "true",_⟩::ts => some (.bool true,ts)
  | ⟨.word "false",_⟩::ts => some (.bool false,ts)
  | _ => none

def entries : Nat → Parser (List Nat)
  | n+1,⟨.number v,_⟩::t => do
    guard (v < 100)
    if let some u := take [.comma] t then
      let (xs,t) ← entries n u
      return (v :: xs,t)
    return ([v],← take [.rp] t)
  | _,_ => none

def constructed (ts : Tokens) : Option (Input × Tokens) := do
  let t ← take [.word "new"] ts
  if let some t := take [.word "Number",.lp] t then
    if let some t := take [.rp] t then return (.box (.number none),t)
    let (a,t) ← argument t
    return (.box (.number (some a)),← take [.rp] t)
  if let some t := take [.word "Boolean",.lp] t then
    let (.bool b,t) ← argument t | none
    return (.box (.boolean b),← take [.rp] t)
  let (xs,t) ← entries 8 (← take [.word "Array",.lp] t)
  guard (2 ≤ xs.length)
  return (.array xs,t)

def result : Parser Number
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.plus,_⟩::⟨.number 0,_⟩::t => some (.posZero,t)
  | ⟨.number n,_⟩::t => if n < 2^53 then some (.ofNat n,t) else none
  | _ => none

def part (seen : Nat) (ts : Tokens) : Option (Check × Nat × Tokens) := do
  let start := same ++ [.word "Number",.lp]
  let (x,seen,t) ← if let some t := take start ts then do
      let (b,t) ← constructed t
      pure (b,seen,t)
    else do
      guard (seen < 5)
      let name := "myobj" ++ Nat.repr (seen + 1)
      let (m,t) ← declare name ts
      let t ← take (start ++ [.word name]) t
      pure (Input.literal name m,seen+1,t)
  let (n,t) ← result (← take [.rp,.comma] t)
  return (⟨x,n⟩,seen,← finish t)

def checks : Nat → Nat → Tokens → Option Program
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,i,ts => do
    let (q,j,t) ← part i ts
    return q :: (← checks n j t)

end Read

def lex := NumberHooks.lex

def parse (ts : Tokens) : Option Program := do
  let p ← Read.checks (ts.length+1) 0 ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.NumberBoxed
