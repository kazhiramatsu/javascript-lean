import Test262MathGatherRun
import Test262BufferSlotsRead

/-!
Repeated method and counter references are tied to the declaration. Postfix increment and throw carry a checked no-line-terminator boundary. The argument prefix is retained with both zero signs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathGather
open JsProof.Values JsProof.Objects
open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take finish)

def lex := BufferSlots.lex

namespace Read

abbrev Terms := List Lexeme
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def same : Terms := [.word "assert",.dot,.word "sameValue",.lp]
def method (name : String) : Terms := [.word "Math",.dot,.word name]

def kind : Reader Bool
  | ⟨.word "Math",_⟩::⟨.dot,_⟩::⟨.word "min",_⟩::ts => some (false,ts)
  | ⟨.word "Math",_⟩::⟨.dot,_⟩::⟨.word "max",_⟩::ts => some (true,ts)
  | _ => none

def number : Reader Nat
  | ⟨.number n,_⟩::ts => if n < 2^53 then some (n,ts) else none
  | _ => none

def text : Reader Text
  | ⟨.str x,_⟩::ts => some (x,ts)
  | _ => none

def direct (ts : Tokens) : Option Program := do
  let t ← take same ts
  if let some t := take [.word "typeof"] t then
    let (g,t) ← kind t
    let read := method (Family.extreme g).name ++ [.dot,.word "length",.comma]
    let (s,t) ← text (← take [.comma] t)
    let (u,t) ← text (← take ([.word "assert",.dot,.word "notSameValue",.lp,
      .word "typeof"] ++ read) (← finish t))
    let (n,t) ← number (← take (same ++ read) (← finish t))
    let [] ← finish t | none
    return .metadata g s u n
  let (g,t) ← kind t
  let [] ← finish (← take [.lp,.lc,.rc,.rp,.comma,.word "NaN"] t) | none
  return .emptyObject g

def hook : Terms := [.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc]
def count (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.increment,false⟩::t ← take (hook ++ [.word name]) ts | none
  take [.semi,.rc,.rc] t

def counter (name : String) (ts : Tokens) : Option Nat := do
  let (n,t) ← number (← take (same ++ [.word name,.comma]) ts)
  let [] ← finish t | none
  return n

def increment (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "valueOf_calls",.eq,.number 0,.semi,
    .word "const",.word "n",.eq] ts
  let t ← count "valueOf_calls" t
  let (g,t) ← kind (← take [.semi] t)
  let t ← take [.lp,.word "NaN",.comma,.word "n",.rp,.semi] t
  return .increment g (← counter "valueOf_calls" t)

def scalar : Reader Number
  | ⟨.word "Infinity",_⟩::t => some (.posInfinity,t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.negInfinity,t)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.number 0,_⟩::t => some (.posZero,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.negZero,t)
  | _ => none

def before : Nat → Reader (List Number)
  | 0,_ => none
  | n+1,t => do
    if let some (v,t) := scalar t then
      let (vs,t) ← before n (← take [.comma] t)
      return (v::vs,t)
    return ([],t)

def abrupt (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "counter",.eq,.number 0,.semi,
    .word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "Math",.dot,.word "hypot",.lp] ts
  let (xs,t) ← before 16 t
  let ⟨.word "new",false⟩::t ← take (hook ++ [.word "throw"]) t | none
  let t ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.comma] t
  let t ← count "counter" t
  let t ← finish (← take [.rp,.semi,.rc] t)
  return .abrupt xs (← counter "counter" t)

end Read

def parse (ts : Tokens) : Option Program :=
  Read.direct ts <|> Read.increment ts <|> Read.abrupt ts

end JsProof.Test262.MathGather
