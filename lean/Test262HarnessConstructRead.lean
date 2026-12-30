import Test262HarnessConstructGate

/-!
The two assertion forms distinguish a non-function argument from a non-constructible function. Line terminators before either arrow are forbidden.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessConstruct
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Assertion where
  | throws (x : NonFunction) (message : Text)
  | returns (fn : Candidate) (expected : Bool)
  deriving Repr, Lean.ToExpr

abbrev Program := List Assertion

namespace Decode
def input : Tokens → Option (NonFunction × Tokens)
  | ⟨.rp,_⟩::ts => some (.missing,ts)
  | ⟨.word "undefined",_⟩::⟨.rp,_⟩::ts => some (.primitive .undef,ts)
  | ⟨.word "null",_⟩::⟨.rp,_⟩::ts => some (.primitive .null,ts)
  | ⟨.word "true",_⟩::⟨.rp,_⟩::ts => some (.primitive (.flag true),ts)
  | ⟨.word "false",_⟩::⟨.rp,_⟩::ts => some (.primitive (.flag false),ts)
  | ⟨.number n,_⟩::⟨.rp,_⟩::ts => some (.primitive (.number (.ofNat n)),ts)
  | ⟨.str s,_⟩::⟨.rp,_⟩::ts => some (.primitive (.text s),ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::⟨.rp,_⟩::ts => some (.object,ts)
  | ⟨.lb,_⟩::⟨.rb,_⟩::⟨.rp,_⟩::ts => some (.array,ts)
  | _ => none

def value : Tokens → Option (Candidate × Tokens)
  | ⟨.word "function",_⟩::⟨.star,_⟩::ts => do
    pure (.generator,← take [.lp,.rp,.lc,.rc] ts)
  | ⟨.word "function",_⟩::ts => do
    pure (.ordinary,← take [.lp,.rp,.lc,.rc] ts)
  | ⟨.lp,_⟩::⟨.rp,_⟩::ts => do
    pure (.arrow,← take [.arrow,.lc,.rc] (← tight ts))
  | ⟨.word "Array",_⟩::⟨.dot,_⟩::ts => do
    pure (.map,← take [.word "prototype",.dot,.word "map"] ts)
  | ⟨.word "Array",_⟩::ts => some (.array,ts)
  | _ => none

def assertion (t : Tokens) : Option (Assertion × Tokens) := do
  let t ← take [.word "assert",.dot] t
  if let some t := take [.word "throws",.lp,.word "Test262Error",.comma,.lp,.rp] t then
    let (x,t) ← input (← take [.arrow,.word "isConstructor",.lp] (← tight t))
    let (label,t) ← textToken (← take [.comma] t)
    return (.throws x label,← take [.rp,.semi] t)
  let (fn,t) ← value (← take [.word "sameValue",.lp,.word "isConstructor",.lp] t)
  let ⟨.word b,_⟩::t ← take [.rp,.comma] t | none
  guard (b == "true" || b == "false")
  pure (.returns fn (b == "true"),← take [.rp,.semi] t)

def rest : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (a,t) ← assertion ts
    pure (a::(← rest fuel t))
end Decode

def parse (ts : Tokens) : Option Program := do
  Decode.rest 32 (← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "isConstructor",
    .comma,.str (ascii "function"),.rp,.semi] ts)

end JsProof.Test262.HarnessConstruct
