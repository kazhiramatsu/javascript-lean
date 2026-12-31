import Test262TemporalBinaryDurationLex

/-!
Read the entire program and check all identifiers, loop targets and assertion operands. The missing semicolon before the closing brace of the throwing loop is supplied by ASI.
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


namespace Read

def beginLoop (name : String) (triple : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "const",.lb,.word "arg",.comma] ts
  let t ← if triple then take [.word "string",.comma] t else some t
  take [.word "descr",.rb,.word "of",.word name,.rp,.lc] t

def validate (name : String) := take [
  .word "assert",.dot,.word "sameValue",.lp,.word name,.dot,.word "toString",.lp,.rp,
  .comma,.word "string",.comma,.word "descr",.rp,.semi,.rc]

def construct (family : String) := take [
  .word "const",.word "instance",.eq,.word "new",.word "Temporal",.dot,.word family,
  .lp,.rp,.semi]

def sign (ts : Tokens) : Option (Bool × Tokens) := do
  let (x,t) ← word (← take [.word "instance",.dot] ts)
  guard (x = "add" ∨ x = "subtract")
  return (x == "subtract",← take [.lp,.word "arg",.rp] t)

def compare (ts : Tokens) : Option Program := do
  let (rows,t) ← table "cases" false ts
  let t ← beginLoop "cases" false t
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Temporal",.dot,
    .word "Duration",.dot,.word "compare",.lp,.word "arg",.comma,.word "arg",.rp,
    .comma,.number 0,.comma,.word "descr",.rp,.semi,.rc] t | none
  return ⟨.compare,rows,[]⟩

def fromBag (ts : Tokens) : Option Program := do
  let (rows,t) ← table "cases" true ts
  let t ← beginLoop "cases" true t
  let t ← take [.word "const",.word "instance",.eq,.word "Temporal",.dot,.word "Duration",
    .dot,.word "from",.lp,.word "arg",.rp,.semi] t
  let [] ← validate "instance" t | none
  return ⟨.fromBag,rows,[]⟩

def clock (ts : Tokens) : Option Program := do
  let (rows,t) ← table "cases" false (← construct "PlainTime" ts)
  let (sub,t) ← sign (← beginLoop "cases" false t)
  let [] ← take [.semi,.rc] t | none
  return ⟨.clock sub,rows,[]⟩

def first (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← beginLoop "balanceFailCases" false ts
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
  let (sub,t) ← sign (← arrow t)
  let (_,t) ← string (← take [.comma,.word "descr",.plus] t)
  return (sub,← take [.rp,.rc] t)

def arithmetic (ts : Tokens) : Option Program := do
  let (xs,t) ← table "balanceFailCases" false (← construct "Duration" ts)
  let (sub,t) ← first t
  let (ys,t) ← table "balanceSuccessCases" true t
  let t ← beginLoop "balanceSuccessCases" true t
  let (last,t) ← sign (← take [.word "const",.word "result",.eq] t)
  guard (sub = last)
  let [] ← validate "result" (← take [.semi] t) | none
  return ⟨.arithmetic sub,xs,ys⟩

end Read

def parse (ts : Tokens) : Option Program :=
  Read.compare ts <|> Read.fromBag ts <|> Read.clock ts <|> Read.arithmetic ts

end JsProof.Test262.TemporalBinaryDuration
