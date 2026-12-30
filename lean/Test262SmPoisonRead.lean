import Test262SmPoisonProtocol

/-!
A single poison object is bound before all experiments. Both the bound receiver and the expected exception have to refer to the declared bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPoison
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take finish numberToken textToken)
open SmDelegate (need delegate eqCheck endCheck terminal produced)

abbrev lex := SmDelegate.lex

def setup (ts : Tokens) : Option Tokens := do
  let ts ← SmShell.counter ts
  let ts ← need [.word "var",.word "log",.eq,.str [],.comma,.word "inner",.comma,.word "outer",.semi,
    .word "var",.word "Poison",.eq,.word "new",.word "Error",.semi,
    .word "function",.word "log_calls",.lp,.word "method",.rp,.lc,.word "return",.word "function",
    .lp,.rp,.lc,.word "log",.addEq,.str [120]] ts
  let ts ← need [.word "return",.word "method",.dot,.word "call",.lp,.word "this",.rp,.semi,.rc] (← finish ts)
  let ts ← take [.rc] (← finish ts)
  need [.word "function",.word "poison",.lp,.word "receiver",.comma,.word "prop",.rp,.lc,
    .word "Object",.dot,.word "defineProperty",.lp,.word "receiver",.comma,.word "prop",.comma,
    .lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "throw",.word "Poison",.rc,.rc,.rp,.semi,.rc] ts

def replaceNext (ts : Tokens) : Option (Poison × Option Nat × Tokens) := do
  let method := need [.word "inner",.dot,.word "next",.eq,.word "function",.lp,.rp,.lc,
    .word "return",.lc] ts
  match method with
  | none => pure (.next,none,ts)
  | some ts =>
    if let some ts := take [.word "done",.colon,.word "true",.comma] ts then
      let ts ← need [.word "get",.word "value",.lp,.rp,.lc,.word "throw",.word "Poison",.rc,
        .rc,.rc,.semi] ts
      pure (.value,none,ts)
    else
      let (n,ts) ← numberToken (← need [.word "get",.word "done",.lp,.rp,.lc,.word "throw",.word "Poison",
        .rc,.comma,.word "value",.colon] ts)
      pure (.done,some n,← take [.rc,.rc,.semi] ts)

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let (size,ts) ← numberToken (← take [.word "inner",.eq,.word "g",.lp] ts)
  let ts ← take [.rp,.semi,.word "outer",.eq,.word "delegate",.lp,.word "inner",.rp,.semi] ts
  let (site,payload,ts) ← replaceNext ts
  let ts ← take [.word "inner",.dot,.word "throw",.eq,.word "log_calls",.lp,
    .word "inner",.dot,.word "throw",.rp,.semi] ts
  let ts ← match site with
    | .next => do
      finish (← take [.word "poison",.lp,.word "inner",.comma,.str [110,101,120,116],.rp] ts)
    | _ => some ts
  let ts ← need [.word "assertThrowsValue",.lp,.word "outer",.dot,.word "next",.dot,.word "bind",
    .lp,.word "outer",.rp,.comma,.word "Poison",.rp,.semi] ts
  let (expected,ts) ← SmDelegate.logCheck ts
  pure (⟨size,site,payload,expected⟩,ts)

def follow : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← probe ts
    pure (x::(← follow n ts))

def parse (ts : Tokens) : Option Program := do
  let (x,ts) ← probe (← setup ts)
  pure (x::(← follow 23 ts))

end JsProof.Test262.SmPoison
