import Test262IntlDigitOptionsSyntax

/-!
No spread or shorthand can inject a getter. Unknown names and
duplicate keys are unsupported. Use assignment-source order for
the initial ordinary object independently of the later Get order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitOptions
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Digits.Access (Entries)
open PromiseMethod (take message)
open IntlReject.Read (throws)

namespace Read
def numberKey (key : String) :=
  key = "minimumFractionDigits" || key = "maximumFractionDigits" ||
  key = "minimumSignificantDigits" || key = "maximumSignificantDigits" ||
  key = "roundingIncrement"

def entries : Nat → Entries → Tokens → Option (Entries × Tokens)
  | 0,_,_ => none
  | n+1,rev,⟨.word k,_⟩::⟨.colon,_⟩::t => do
    guard (!rev.any (fun kv => decide (kv.1 = k)))
    let (x,t) ← if k = "roundingPriority" then do
        let ⟨.str s,_⟩::tail := t | none
        pure (Intl.Locales.text s,tail)
      else do
        guard (numberKey k)
        let (v,tail) ← numeric t
        pure (value v,tail)
    let rev := (k,x)::rev
    if let ⟨.rc,_⟩::t := t then return (rev.reverse,t)
    entries n rev (← take [.comma] t)
  | _,_,_ => none

def rejection (ts : Tokens) : Option (Trial × Tokens) := do
  let (kind,t) ← if let some t := throws "RangeError" ts then pure (false,t)
    else pure (true,← throws "TypeError" ts)
  let (xs,t) ← entries 6 [] (← take (call ++ [.lb,.rb,.comma,.lc]) t)
  return (.reject xs kind,← message (← take [.rp,.semi,.rc] t))

def trials : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← if let ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::_ := ts
      then currency ts else rejection ts
    return x::(← trials n t)
end Read

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "let",_⟩::_ := ts then return [← Read.endpoint ts]
  Read.trials 20 ts
end JsProof.Test262.IntlDigitOptions
