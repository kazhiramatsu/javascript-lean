import Test262TemporalDurationExactSumLex

/-!
Bind the BigInt variable once and require the stated factor chain, grouping, radix and Number conversion at every call site. Direct integer expectations take a different branch.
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

namespace Read

def init (ts : Tokens) : Option (Source × Tokens) := do
  let t ← take [.word "const",.word "nanos",.eq] ts
  if let some t := take [.word "BigInt",.lp] t then
    let (n,t) ← big (← take [.rp,.plus] (← maxToken t))
    return (.increment n,← take [.semi] t)
  let (x,t) ← big t
  let (y,t) ← big (← take [.star] t)
  return (.multiply x y,← take [.semi] t)

def amount (expected : Nat) (ts : Tokens) : Option Tokens := do
  let (n,t) ← big ts
  guard (n = expected)
  return t

def product : List Nat → Tokens → Option Tokens
  | [],ts => some ts
  | [a],ts => amount a ts
  | a::b::xs,ts => do
    product (b::xs) (← take [.star] (← amount a ts))

def divisor (xs : List Nat) (ts : Tokens) : Option Tokens := do
  match xs with
  | [] => none
  | [_] => product xs ts
  | _ =>
    let t ← product xs (← take [.lp] ts)
    take [.rp] t

def day (ts : Tokens) : Option (Bool × Tokens) := do
  let plus := take [.number 1,.plus] ts
  let t ← take [.word "Number",.lp,.lp,.word "nanos",.word "#div"] (plus.getD ts)
  let t ← divisor [24,60,60,1000000000] t
  return (plus.isSome,← take [.rp,.rp,.comma] t)

def middle (scales : List Nat) (radix : Nat) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Number",.lp,.lp,.word "nanos",.word "#div"] ts
  let t ← amount radix (← take [.rp,.word "#mod"] (← divisor scales t))
  take [.rp,.comma] t

def formula (src : Source) (ts : Tokens) : Option (Goal × Tokens) := do
  let (plus,t) ← day ts
  let t ← middle [60,60,1000000000] 24 t
  let t ← middle [60,1000000000] 60 t
  let t ← middle [1000000000] 60 t
  let t ← middle [1000000] 1000 t
  let t ← middle [1000] 1000 t
  let t ← amount 1000 (← take [.word "Number",.lp,.word "nanos",.word "#mod"] t)
  return (.fromTime src plus,← take [.rp,.comma] t)

def direct (ts : Tokens) : Option (Goal × Tokens) := do
  let t ← take [.number 0,.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma] ts
  let (us,t) ← numeral t
  let (ns,t) ← numeral (← take [.comma] t)
  return (.direct us ns,← take [.comma] t)

end Read

end JsProof.Test262.TemporalDurationExactSum
