import Test262IntlDurationDigitalDeclarations

/-!
Read individual assertions or all literal pairs in a destructuring loop. Both forms bind the exact expected text to the call site and consume all tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationDigital
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)

namespace Read

def input (env : Table Fields) : Reader Fields
  | ⟨.word name,_⟩::t => do return (← lookup env name,t)
  | ts => argument ts

def calls (env : Table Fields) (alias : Bool) : Nat → Tokens → Option (List Request)
  | _,[] => some []
  | n+1,ts => do
    let ⟨.word name,_⟩::ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts | none
    let ts ← take [.dot,.word "format",.lp] ts
    let (xs,t) ← input env ts
    let ⟨.str expected,_⟩::ts ← take [.rp,.comma] t | none
    let t ← take [.comma,.word (if alias then "#style" else "#plain"),.rp,.semi] ts
    return ⟨name,xs,expected⟩::(← calls env alias n t)
  | _,_ => none

def pairs : Nat → Reader (List Request)
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,⟨.lb,_⟩::ts => do
    let (xs,t) ← argument ts
    let ⟨.comma,_⟩::⟨.str expected,_⟩::t := t | none
    let t ← take [.rb,.comma] t
    let (rest,t) ← pairs n t
    return (⟨"df",xs,expected⟩::rest,t)
  | _,_ => none

def loop (ts : Tokens) : Option (List Request) := do
  let t ← take [.word "const",.word "durations",.eq,.lb] ts
  let (xs,t) ← pairs 20 t
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word "duration",.comma,
    .word "expected",.rb,.word "of",.word "durations",.rp,.lc] t
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "df",.dot,.word "format",
    .lp,.word "duration",.rp,.comma,.word "expected",.comma,.word "#json",.rp,.semi,.rc] t | none
  return xs

end Read

def parse (ts : Tokens) : Option Program := do
  let locale := take Read.locale ts
  let (env,t) ← Read.constants 16 (locale.getD ts)
  let style := take Read.style t
  let (ctors,t) ← Read.instances locale.isSome style.isSome 12 (style.getD t)
  guard (!ctors.isEmpty)
  match t with
  | ⟨.word "const",_⟩::_ =>
    guard env.isEmpty
    return ⟨ctors,← Read.loop t,true⟩
  | _ => return ⟨ctors,← Read.calls env style.isSome 20 t,false⟩

end JsProof.Test262.IntlDurationDigital
