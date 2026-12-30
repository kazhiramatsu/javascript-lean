import Test262DateSetterEffectsRead

/-! The second var has no reads or writes before its zero initializer.
The projection can preallocate its zero counter from the beginning. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096
open JsProof.Test262.Runtime (Tokens)

def beginningOfScript : Tokens → Option Tokens
  | ⟨.word "var",_⟩::⟨.word "global",_⟩::⟨.eq,_⟩::⟨.number 0,_⟩::⟨.semi,_⟩::
    ⟨.word "var",_⟩::⟨.word "date",_⟩::⟨.semi,_⟩::rest => some rest
  | _ => none

def declaration : Tokens → Option Tokens
  | ⟨.word "var",_⟩::⟨.word "secondGlobal",_⟩::⟨.eq,_⟩::⟨.number 0,_⟩::⟨.semi,_⟩::rest =>
    some rest
  | _ => none

def readRow (late : Bool) (ts : Tokens) : Option (Row × Bool × Tokens) := do
  if !late then
    if let some rest := declaration ts then
      let (r,tail) ← one true rest
      return (r,true,tail)
  let (r,tail) ← one late ts
  return (r,late,tail)

def rows : Nat → Bool → Tokens → Option Program
  | _,_,[] => some []
  | n+1,late,ts => do
    let (r,next,t) ← readRow late ts
    return r::(← rows n next t)
  | _,_,_ => none

def parse (ts : Tokens) : Option Program := do
  let rest ← beginningOfScript ts
  guard (!rest.isEmpty)
  rows 64 false rest

end JsProof.Test262.DateSetterEffects
