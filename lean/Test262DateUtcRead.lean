import Test262DateUtcRun
import Test262NumberRangeTerms
import Test262ArrayLengthRestoreRead

/-!
Complete SameValue or notSameValue assertions over static Date.UTC.
No name bindings or object conversions. Only a numeric expectation
may follow the call. An undefined operand is different from omission.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateUtc
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (endAssert)

abbrev lexAll := NumberRange.lexAll

def magnitude (neg : Bool) : Reader DateFields.Term
  | ⟨.number n,_⟩::t => some (.integer neg n,t)
  | ⟨.tenths n p,_⟩::t => some (.decimal neg n p,t)
  | ⟨.word "Infinity",_⟩::t => some (.infinity neg,t)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | _ => none

def numeric : Reader DateFields.Term
  | ⟨.minus,_⟩::t => magnitude true t
  | ⟨.plus,_⟩::t => magnitude false t
  | t => magnitude false t

def operand : Reader DateFields.Term
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | t => numeric t

def args : Nat → Reader (List DateFields.Term)
  | _,⟨.rp,_⟩::t => some ([],t)
  | 0,_ => none
  | k+1,t => do
    let (x,t) ← operand t
    match t with
    | ⟨.rp,_⟩::tail => return ([x],tail)
    | ⟨.comma,_⟩::tail =>
      let (xs,tail) ← args k tail
      return (x::xs,tail)
    | _ => none

def row (ts : Tokens) : Option (Row × Tokens) := do
  let ⟨.word method,_⟩::t ← take [.word "assert",.dot] ts | none
  guard (method == "sameValue" || method == "notSameValue")
  let (args,t) ← args 7 (← take [.lp,.word "Date",.dot,.word "UTC",.lp] t)
  let (expected,t) ← numeric (← take [.comma] t)
  return (⟨args,expected,method == "sameValue"⟩,← endAssert t)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row t
    return r::(← rows n t)

def parse (ts : Tokens) : Option Program := do
  let p ← rows 20 ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.DateUtc
