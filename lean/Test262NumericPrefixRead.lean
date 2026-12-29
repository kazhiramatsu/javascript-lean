import Test262NumericPrefixLex

/-!
Direct numeric assertions must read the same global and complete each
call. A second call on the right executes independently. The optional
third argument is restricted to a literal string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values JsProof.Objects

namespace Read

def op : String → Option Op
  | "parseInt" => some .integer
  | "parseFloat" => some .floating
  | _ => none

def textInput : Parser Datum
  | .raw (.str units)::ts => some (.text units,ts)
  | .raw (.word "null")::ts => some (.null,ts)
  | .raw (.word "undefined")::ts => some (.undef,ts)
  | .raw (.word "true")::ts => some (.flag true,ts)
  | .raw (.word "false")::ts => some (.flag false,ts)
  | _ => none

def unsigned : Parser Number
  | .numeral n::ts => some (n,ts)
  | .raw (.word "NaN")::ts => some (.nan,ts)
  | .raw (.word "Infinity")::ts => some (.posInfinity,ts)
  | .raw (.word "Number")::.raw .dot::.raw (.word "POSITIVE_INFINITY")::ts => some (.posInfinity,ts)
  | .raw (.word "Number")::.raw .dot::.raw (.word "NEGATIVE_INFINITY")::ts => some (.negInfinity,ts)
  | _ => none

def numeric : Parser Number
  | .raw .plus::ts => unsigned ts
  | .raw .minus::ts => do
    let (n,t) ← unsigned ts
    return (n.negate,t)
  | ts => unsigned ts

def argument (ts : Tokens) : Option (Datum × Tokens) := do
  if let some result := textInput ts then return result
  let (n,t) ← numeric ts
  return (.number n,t)

def afterInput (k : Op) (x : Datum) : Parser Call
  | .raw .rp::ts => some (⟨k,x,none⟩,ts)
  | .raw .comma::ts => do
    guard (k = .integer)
    let (r,.raw .rp::t) ← argument ts | none
    return (⟨k,x,some r⟩,t)
  | _ => none

def invoke (k : Op) : Parser Call
  | .raw (.word name)::.raw .lp::ts => do
    guard (name = k.name)
    let (x,t) ← textInput ts
    afterInput k x t
  | _ => none

def expected (k : Op) (ts : Tokens) : Option (Expected × Tokens) := do
  if let some (n,t) := numeric ts then return (.number n,t)
  let (c,t) ← invoke k ts
  return (.call c,t)

def finish : Tokens → Option Tokens
  | .raw .rp::.raw .semi::ts => some ts
  | .raw .comma::.raw (.str _)::.raw .rp::.raw .semi::ts => some ts
  | _ => none

def row (k : Op) : Parser Probe
  | .raw (.word "assert")::.raw .dot::.raw (.word "sameValue")::.raw .lp::ts => do
    let (left,.raw .comma::t) ← invoke k ts | none
    let (right,t) ← expected k t
    return (⟨left,right⟩,← finish t)
  | _ => none

def rows (k : Op) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← row k ts
    return q :: (← rows k n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let _::_::_::_::.raw (.word name)::_ := ts | none
  let k ← Read.op name
  return ⟨k,← Read.rows k ts.length ts⟩

end JsProof.Test262.NumericPrefix
