import Test262FunctionProxyMetadataTokens

/-! Primitive inputs and expectations use a common parser. MAX_SAFE_INTEGER denotes its standard positive value. String values never undergo Number conversion in bind. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def natural (n : Nat) (negative : Bool) (t : Tokens) : Option (Datum × Tokens) := do
  guard (n ≤ 9007199254740991)
  let x := Values.Number.ofNat n
  return (.number (if negative then x.negate else x),t)

def value : Tokens → Option (Datum × Tokens)
  | ⟨.number n,_⟩::ts => natural n false ts
  | ⟨.minus,_⟩::⟨.number n,_⟩::ts => natural n true ts
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ts => do
    natural 9007199254740991 false (← take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"] ts)

def readValue (ts : Tokens) : Option (Datum × Tokens) := do
  let (d,t) ← value (← take [.comma] ts)
  return (d,← take [.rp,.semi] t)

def slotOf : Tokens → Option (Slot × Tokens)
  | ⟨.word "name",_⟩::t => some (.name,t)
  | ⟨.word "length",_⟩::t => some (.length,t)
  | _ => none

def fieldOf : Tokens → Option (Slot × Tokens)
  | ⟨.str s,_⟩::t =>
    if s = ascii "name" then some (.name,t)
    else if s = ascii "length" then some (.length,t) else none
  | _ => none

end JsProof.Test262.FunctionProxyMetadata
