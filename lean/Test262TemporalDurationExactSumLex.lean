import Test262TemporalDurationExactSumRun
import Test262TemporalBinaryDurationLex

/-!
The scanner keeps Number and BigInt literals distinct, removes decimal separators only between digits and recognizes division without consuming comment openers. Parse ordered record expressions including signed offsets.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExactSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Literal)
open TemporalDurationExcess (Env Context action signs)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (Resolved resolved)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Resolution (Captured Saved field save)
open Objects.Temporal.SubsecondShift (maximum)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm}
open TemporalLex (Reader take word string)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if c = '%' then
      return ⟨.js (.word "#mod"),line⟩ :: (← scan fuel false cs)
    if c = '/' && cs.head? != some '/' && cs.head? != some '*' then
      return ⟨.js (.word "#div"),line⟩ :: (← scan fuel false cs)
    if let some (n,rest) := TemporalInvalid.big c cs then
      guard (n < 10^28)
      return ⟨.big n,line⟩ :: (← scan fuel false rest)
    if digit c then
      let (n,rest) ← TemporalBinaryDuration.numeral (c.toNat-48) cs
      guard (n < 10^28)
      return ⟨.js (.number n),line⟩ :: (← scan fuel false rest)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported duration sum token"

namespace Read

def big : Reader Nat
  | ⟨.big n,_⟩::ts => some (n,ts)
  | _ => none

def numeral : Reader Nat
  | ⟨.js (.number n),_⟩::ts => some (n,ts)
  | _ => none

def maxToken := take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"]

def base (ts : Tokens) : Option (Base × Tokens) := do
  if let some t := maxToken ts then return (.maxSafe,t)
  let (x,t) ← TemporalBinaryDuration.Read.signed ts
  return (.number x,t)

def scalar (ts : Tokens) : Option (Expression × Tokens) := do
  let (x,t) ← base ts
  if let some t := take [.plus] t then
    let (n,t) ← numeral t
    return (.add x n,t)
  if let some t := take [.minus] t then
    let (n,t) ← numeral t
    guard (n > 0)
    return (.add x (-(n : Int)),t)
  return (.simple x,t)

def part : Reader Part := fun ts => do
  let (name,t) ← word ts
  let k ← match name with
    | "days" => some Part.days
    | "seconds" => some .seconds
    | "microseconds" => some .microseconds
    | "nanoseconds" => some .nanoseconds
    | _ => none
  return (k,← take [.colon] t)

def entries : Nat → Reader Record
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (k,t) ← part ts
    let (v,t) ← scalar t
    if let some t := take [.comma] t then
      let (rest,t) ← entries fuel t
      return ((k,v)::rest,t)
    return ([(k,v)],t)

def declare (keyword name : String) (ts : Tokens) : Option (Record × Tokens) := do
  let t ← take [.word keyword,.word name,.eq,.word "Temporal",.dot,.word "Duration",.dot,
    .word "from",.lp,.lc] ts
  let (xs,t) ← entries 4 t
  return (xs,← take [.rc,.rp,.semi] t)

end Read

end JsProof.Test262.TemporalDurationExactSum
