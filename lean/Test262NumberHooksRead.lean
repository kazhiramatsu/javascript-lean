import Test262NumberHooksRun
import Test262BufferSlotsRead

/-!
Restricted productions after throw and return prohibit a line break. Every argument in the unreachable failure expression is checked, including the repeated receiver. Both object literals and all four invocation forms are part of the parsed script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberHooks
open JsProof.Values JsProof.Objects
open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take finish)

def lex := BufferSlots.lex

namespace Read

abbrev Terms := List Lexeme
abbrev Parser (A : Type) := Tokens → Option (A × Tokens)

def expression : Parser Body
  | ⟨.word "return",_⟩::⟨.str s,false⟩::ts => some (.text s,ts)
  | ⟨.word "return",_⟩::⟨.word "new",false⟩::⟨.word "Object",_⟩::ts =>
    some (.fresh,(take [.lp,.rp] ts).getD ts)
  | ⟨.word "throw",_⟩::⟨.word "new",false⟩::ts => do
    return (.raise,← take [.word "Test262Error",.lp,.rp] ts)
  | _ => none

def method (name : String) : Terms := [.word name,.colon,.word "function",.lp,.rp,.lc]

def hook (name : String) (ts : Tokens) : Option (Body × Tokens) := do
  let (v,t) ← expression (← take (method name) ts)
  return (v,← take [.rc] ((take [.semi] t).getD t))

def ignored (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.word "return",_⟩::⟨.number n,false⟩::ts ← take (method "ToNumber") ts | none
  guard (n < 2^53)
  return (n,← take [.semi,.rc] ts)

def pair (i : Option Nat) (ts : Tokens) : Option (Methods × Tokens) := do
  if let some (v,t) := hook "valueOf" ts then
    if let some t := take [.comma] t then
      let (s,t) ← hook "toString" t
      return (⟨some v,some s,i,false⟩,t)
    return (⟨some v,none,i,false⟩,t)
  let (s,t) ← hook "toString" ts
  if let some t := take [.comma] t then
    let (v,t) ← hook "valueOf" t
    return (⟨some v,some s,i,true⟩,t)
  return (⟨none,some s,i,false⟩,t)

def methods (ts : Tokens) : Option (Methods × Tokens) := do
  if let some (i,t) := ignored ts then
    if let some t := take [.comma] t then pair (some i) t
    else pure (⟨none,none,some i,false⟩,t)
  else pair none ts

def declare (name : String) (ts : Tokens) : Option (Methods × Tokens) := do
  let (m,t) ← methods (← take [.word "var",.word name,.eq,.lc] ts)
  let t ← take [.rc] t
  if let some t := take [.semi] t then return (m,t)
  let ⟨.word _,true⟩::_ := t | none
  return (m,t)

def call (id : String) : Terms := [.word "Number",.lp,.word id,.rp]
def same : Terms := [.word "assert",.dot,.word "sameValue",.lp]
def caught : Terms := [.rc,.word "catch",.lp,.word "e",.rp,.lc]

def fail (arg : Terms) (ts : Tokens) : Option Tokens := do
  let ⟨.word "throw",_⟩::⟨.word "new",false⟩::ts := ts | none
  let ⟨.str _,_⟩::ts ← take [.word "Test262Error",.lp] ts | none
  take ([.plus,.lp] ++ arg ++ [.rp,.rp,.semi]) ts

def block (ts : Tokens) : Option Program := do
  let (m,t) ← declare "__obj" ts
  if let some t := take (same ++ call "__obj" ++ [.comma]) t then
    let ⟨.number n,_⟩::t := t | none
    guard (n < 2^53)
    let t ← fail [.word "e"] (← take caught (← finish t))
    let [] ← take [.rc] t | none
    return .fallback m n
  let t ← fail (call "__obj") (← take (call "__obj" ++ [.semi]) t)
  let t ← take (caught ++ same ++ [.word "e",.word "instanceof",.word "TypeError",
     .comma,.word "true"]) t
  let [] ← take [.rc] (← finish t) | none
  return .denial m

def callback (ts : Tokens) : Option (Invocation × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc] ts
  let newTarget := take [.word "new"] t
  let (site,t) ← if let some t := take (call "obj1") (newTarget.getD t) then
      pure (Site.left,t)
    else do
      pure (Site.right,← take (call "obj2") (newTarget.getD t))
  return (⟨site,newTarget.isSome⟩,← finish (← take [.semi,.rc] t))

def parseAll (ts : Tokens) : Option Program := do
  if let some t := take [.word "try",.lc] ts then block t
  else do
    let (a,t) ← declare "obj1" ts
    let (b,t) ← declare "obj2" t
    let (w,t) ← callback t
    let (x,t) ← callback t
    let (y,t) ← callback t
    let (z,[]) ← callback t | none
    pure (.abrupt a b [w,x,y,z])

end Read

def parse := Read.parseAll

end JsProof.Test262.NumberHooks
