import Test262IntlDurationTimeHelper

/-!
Read the operands of every table expression, including operator
precedence. The complete script must run the invalid loop first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)

def Prefix.literal : Prefix → String
  | .milli => "#9007199254740992_000"
  | .micro => "#9007199254740992_000_000"
  | .nano => "#9007199254740992_000_000_000"

def Prefix.exponent : Prefix → String
  | .milli => "#1e3"
  | .micro => "#1e6"
  | .nano => "#1e9"

namespace Read
def safe : List Lexeme := [.word "Number",.dot,.word "MAX_SAFE_INTEGER"]
def base (good : Bool) := if good then safe else [.lp] ++ safe ++ [.plus,.number 1,.rp]

def form (good : Bool) : Formula → List Lexeme
  | .coarse n => [.word "Math",.dot,.word (if good then "floor" else "ceil"),.lp] ++
    base good ++ [.word "#/",.number n,.rp]
  | .seconds => if good then safe else safe ++ [.plus,.number 1]
  | .multiply scale => base good ++ [.star,.word scale.exponent]
  | .literal scale => if good then [.word "nextDown",.lp,.word scale.literal,.rp]
    else [.word scale.literal]

def row (good : Bool) : Reader Period
  | ⟨.word name,_⟩::t => do
    let k ← periods.find? fun x => x.axis.name == name
    let t ← take [.colon,.lb] t
    let t ← take (k.forms.flatMap fun f => form good f ++ [.comma]) t
    return (k,← take [.rb,.comma] t)
  | _ => none

def table (good : Bool) : Nat → Reader (List Period)
  | _,⟨.rc,_⟩::⟨.semi,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (k,t) ← row good t
    let (ks,t) ← table good n t
    return (k::ks,t)

def values (good : Bool) := if good then "validValues" else "invalidValues"

def init (good : Bool) (t : Tokens) : Option (List Period × Tokens) := do
  table good 7 (← take [.word "const",.word (values good),.eq,.lc] t)

def loop (good : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "let",.lb,.word "unit",.comma,.word "values",.rb,
    .word "of",.word "Object",.dot,.word "entries",.lp,.word (values good),.rp,.rp,.lc] ts
  let t ← take (IntlDurationPower.Read.each "value" "values") t
  take [.rc] (← IntlDurationPower.Read.pair good t)
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take IntlDurationPower.Read.init (← Read.previous "let" ts)
  let (bad,t) ← Read.init false t
  let (good,t) ← Read.init true t
  let [] ← Read.loop true (← Read.loop false t) | none
  return ⟨bad,good⟩
end JsProof.Test262.IntlDurationTime
