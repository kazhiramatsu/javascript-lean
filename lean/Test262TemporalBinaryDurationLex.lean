import Test262TemporalBinaryDurationRun

/-!
Parse the literal tables as source data. Preserve the exact decimal coefficient for both signs and decode message strings as UTF-16.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
open TemporalLex (take word string arrow Reader)


abbrev Tokens := TemporalLex.Tokens

/-- Integral decimal NumericLiteral with separators between decimal digits.
    Keep the coefficient until the signed literal can be rounded. -/
def numeral (n : Nat) : List Char → Option (Nat × List Char)
  | [] => some (n,[])
  | '_'::c::cs => do
    guard (n > 0 && digit c)
    numeral (10*n+c.toNat-48) cs
  | c::cs => do
    if digit c then
      guard (n > 0)
      numeral (10*n+c.toNat-48) cs
    else
      guard (!idPart c && c != '.')
      return (n,c::cs)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if digit c then
      let (n,t) ← numeral (c.toNat-48) cs
      guard (n < 10^24)
      return ⟨.js (.number n),line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported duration coefficient or token"

namespace Read

def signed : Reader Int
  | ⟨.js .minus,_⟩::⟨.js (.number (n+1)),_⟩::ts => some (.negSucc n,ts)
  | ⟨.js (.number n),_⟩::ts => some (.ofNat n,ts)
  | _ => none

def record (ts : Tokens) : Option (Bag × Tokens) := do
  let t ← take [.lc] ts
  let (seconds,t) ← match take [.word "seconds",.colon] t with
    | none => some (none,t)
    | some t => do
      let (s,t) ← signed t
      pure (some s,← take [.comma] t)
  let (ms,t) ← signed (← take [.word "milliseconds",.colon] t)
  let (us,t) ← signed (← take [.comma,.word "microseconds",.colon] t)
  return (⟨seconds,ms,us⟩,← take [.comma,.rc] t)

def row (triple : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  let (a,t) ← record (← take [.lb] ts)
  let (expect,t) ← if triple then do
      let (s,t) ← string (← take [.comma] t)
      pure (some s,t)
    else some (none,t)
  let (desc,t) ← string (← take [.comma] t)
  return (⟨a,expect,desc⟩,← take [.rb,.comma] t)

def table (name : String) (triple : Bool) (ts : Tokens) : Option (List Row × Tokens) := do
  let (x,t) ← row triple (← take [.word "const",.word name,.eq,.lb] ts)
  let (y,t) ← row triple t
  return ([x,y],← take [.rb,.semi] t)

end Read

end JsProof.Test262.TemporalBinaryDuration
