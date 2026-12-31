import Test262TemporalDurationExcessRun
import Test262TemporalBinaryDurationLex

/-!
Duration bound literals with decimal separators and exponent notation. The exponent is applied before binary64 conversion, with no intervening Float operation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}
open TemporalLex (take word arrow Reader)

abbrev Tokens := TemporalLex.Tokens

def dropFixed : List Char → List Char → Option (List Char)
  | [],rest => some rest
  | a::xs,b::ys => if a = b then dropFixed xs ys else none
  | _,_ => none

/-- Read c.ddd…e+q only if the value before rounding is integral.
    Preserve the fractional width including leading zeroes. -/
def fraction (n places : Nat) : List Char → Option (Nat × List Char)
  | 'e'::'+'::c::cs => do
    guard (0 < places && digit c)
    let (q,t) ← TemporalBinaryDuration.numeral (c.toNat-48) cs
    guard (places ≤ q ∧ q ≤ 25)
    return (n*10^(q-places),t)
  | c::cs => do
    guard (digit c && places < 25)
    fraction (10*n+c.toNat-48) (places+1) cs
  | [] => none

def coefficient (c : Char) : List Char → Option (Nat × List Char)
  | '.'::t => fraction (c.toNat-48) 0 t
  | t => TemporalBinaryDuration.numeral (c.toNat-48) t

def message := "`subtracting the negation of a large duration from the duration is out of bounds: ${duration}`"

/-- Reserve the non-JS marker for the single supported template literal.
    A quoted string or a BigInt cannot produce it in this scanner. -/
def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if digit c then
      let (n,t) ← coefficient c cs
      guard (n < 10^26)
      return ⟨.js (.number n),line⟩ :: (← scan fuel false t)
    if c = '`' then
      let t ← dropFixed (bytes message) (c::cs)
      return ⟨.big 0,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported duration bound or template"

end JsProof.Test262.TemporalDurationExcess
