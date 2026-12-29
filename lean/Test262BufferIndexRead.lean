import Test262BufferIndexNumbers

/-!
The two objects each have a single side-effect-free return expression. Reject all
extra code and unrecognized numeric spellings. Every length query reads the result
of the immediately preceding assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferIndex
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take family ascii finish value field same)


abbrev lex := BufferBuild.lex

namespace Read

def hook (name method : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,false⟩ :: r ← take [.word "var",.word name,.eq,.lc,.word method,
    .colon,.word "function",.lp,.rp,.lc,.word "return"] ts | none
  guard (n ≤ 65536)
  return (n,← take [.semi,.rc,.rc,.semi] r)

def numeric (neg : Bool) : Tokens → Option (Build.Atom × Tokens)
  | ⟨.word "0.99999",_⟩ :: ts => do
    return (.primitive (.number (← fraction neg 99999 5)),ts)
  | ⟨.tenths n d,_⟩ :: ts => do
    guard (n ≤ 65536 ∧ d < 10)
    return (.primitive (.number (← fraction neg (n*10+d) 1)),ts)
  | ⟨.number n,_⟩ :: ts =>
    let x := Number.ofNat n
    some (.primitive (.number (if neg then x.negate else x)),ts)
  | _ => none

def atom (x y : Nat) : Tokens → Option (Build.Atom × Tokens)
  | ⟨.word "obj1",_⟩ :: ts => some (.valueOf x,ts)
  | ⟨.word "obj2",_⟩ :: ts => some (.toString y,ts)
  | ⟨.word "true",_⟩ :: ts => some (.primitive (.flag true),ts)
  | ⟨.word "false",_⟩ :: ts => some (.primitive (.flag false),ts)
  | ⟨.word "null",_⟩ :: ts => some (.primitive .null,ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.primitive .undef,ts)
  | ⟨.word "NaN",_⟩ :: ts => some (.primitive (.number .nan),ts)
  | ⟨.str msg,_⟩ :: ts => do
    guard ((asNumeric msg).isSome)
    return (.primitive (.text msg),ts)
  | ⟨.minus,_⟩ :: ts => numeric true ts
  | ts => numeric false ts

def measure (x y : Nat) (ts : Tokens) : Option (BufferBuild.Case × Tokens) := do
  let (s,r) ← BufferBuild.Read.kind (← take [.word "buffer",.eq,.word "new"] ts)
  let (length,r) ← atom x y r
  let (.byteLength flavor,expected,r) ← same "buffer" s (← take [.rp,.semi] r) | none
  return (⟨{shared := s,length := length},.field (.byteLength flavor) expected⟩,r)

def measures (x y : Nat) : Nat → Tokens → Option Program
  | 0, _ => none
  | fuel+1, ts => do
    let (one,r) ← measure x y ts
    if r.isEmpty then return [one]
    return one :: (← measures x y fuel r)

end Read

def parse (ts : Tokens) : Option Program := do
  let (x,r) ← Read.hook "obj1" "valueOf" ts
  let (y,r) ← Read.hook "obj2" "toString" r
  Read.measures x y 24 (← take [.word "var",.word "buffer",.semi] r)

end JsProof.Test262.BufferIndex
