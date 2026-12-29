import Test262BufferBuildLex
import Test262Decimal

/-!
The closed constructor grammar consumes complete argument lists. Unknown values,
attribute mismatches and extra effects cause rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBuild
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take family ascii finish value field same)



namespace Read

def numeric : Tokens → Option (Number × Tokens)
  | ⟨.word "NaN",_⟩ :: ts => some (.nan,ts)
  | ⟨.word "Infinity",_⟩ :: ts => some (.posInfinity,ts)
  | ⟨.number n,_⟩ :: ts => some (.ofNat n,ts)
  | ⟨.tenths 1 1,_⟩ :: ts => do return (← Decimal.ofParts false 11 (-1),ts)
  | _ => none

def signed : Tokens → Option (Number × Tokens)
  | ⟨.plus,_⟩ :: ts => numeric ts
  | ⟨.minus,_⟩ :: ts => do
    let (n,r) ← numeric ts
    return (n.negate,r)
  | ts => numeric ts

def atom : Tokens → Option (Build.Atom × Tokens)
  | ⟨.word "undefined",_⟩ :: ts => some (.primitive .undef,ts)
  | ts => do
    let (x,r) ← signed ts
    return (.primitive (.number x),r)

def option : Tokens → Option (Build.Options × Tokens)
  | ⟨.word "null",_⟩ :: ts => some (.primitive .null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.primitive (.flag true),ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.primitive .undef,ts)
  | ⟨.word "1n",_⟩ :: ts => some (.primitive (.big 1),ts)
  | ⟨.word "Symbol",_⟩ :: ts => do return (.symbol,← take [.lp,.number 3,.rp] ts)
  | ⟨.str msg,_⟩ :: ts => some (.primitive (.text msg),ts)
  | ⟨.number n,_⟩ :: ts => some (.primitive (.number (.ofNat n)),ts)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.empty,ts)
  | ⟨.lc,_⟩ :: ts => do
    let (x,r) ← atom (← take [.word "maxByteLength",.colon] ts)
    return (.field x,← take [.rc] r)
  | _ => none

def kind (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word c,_⟩ :: r := ts | none
  return (← family c,← take [.lp] r)

def request (ts : Tokens) : Option (Build.Request × Tokens) := do
  let (target,r) := match take [.word "new"] ts with
    | some t => (Target.intrinsic,t)
    | none => (.absent,ts)
  let (s,r) ← kind r
  if let some t := take [.rp] r then return (⟨s,target,.primitive .undef,.omitted⟩,t)
  let (x,r) ← atom r
  if let some t := take [.rp] r then return (⟨s,target,x,.omitted⟩,t)
  let (y,r) ← option (← take [.comma] r)
  return (⟨s,target,x,y⟩,← take [.rp] r)

def classOf : String → Option Build.Error
  | "RangeError" => some .range
  | "TypeError" => some .type
  | "Test262Error" => some (.thrown testError)
  | _ => none

def beginThrows (ts : Tokens) : Option (Build.Error × Tokens) := do
  let ⟨.word name,_⟩ :: r ← take [.word "assert",.dot,.word "throws",.lp] ts | none
  return (← classOf name,← take [.comma,.word "function",.lp,.rp,.lc] r)

def thrown (ts : Tokens) : Option (Case × Tokens) := do
  let (e,r) ← beginThrows ts
  let (req,r) ← request r
  return (⟨req,.error e⟩,← finish (← take [.semi,.rc] r))

def inline (ts : Tokens) : Option (Case × Tokens) := do
  let (req,r) ← request (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let ⟨.word name,_⟩ :: r ← take [.dot] r | none
  let k ← field req.shared (ascii name)
  let (v,r) ← value (← take [.comma] r)
  return (⟨req,.field k v⟩,← finish r)

def declared (ts : Tokens) : Option (Case × Tokens) := do
  let ⟨.word name,_⟩ :: r ← take [.word "var"] ts | none
  guard (["buffer","positiveZero","negativeZero"].contains name)
  let (req,r) ← request (← take [.eq] r)
  let (k,v,r) ← same name req.shared (← take [.semi] r)
  return (⟨req,.field k v⟩,r)

def repeated : Nat → Tokens → Option Program
  | 0, _ => none
  | fuel+1, ts => do
    let (q,r) ← thrown ts <|> inline ts <|> declared ts
    if r.isEmpty then return [q]
    return q :: (← repeated fuel r)

end Read

end JsProof.Test262.BufferBuild
