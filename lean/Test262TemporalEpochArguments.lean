import Test262TemporalEpochProgram

/-!
Keep constructor references, result names and both comparison directions
separate. Only two distinct data properties are permitted in the UTC
wrapper. Their relative insertion order is unobservable for these Gets.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEpoch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Epoch
open TemporalInvalid (Op Site Realm Live Ready Attempt Fixture)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)
open TemporalRound (Point)
open TemporalLeap (argument permitted invoke useReject Entered Copies)
open Rounding (Civil)
open TemporalLex (word string take family endTest Reader)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Parser

def id (ts : Tokens) : Option (String × Tokens) := do
  let (k,t) ← word ts
  guard (["datetime","zoned","plain","instance","time","date","pdt","zdt","result",
    "result1","result2","diff","newpdt","newzdt","other","arg"].contains k)
  return (k,t)

def declaration (ts : Tokens) : Option (Fixture × Tokens) := do
  let (k,t) ← id (← take [.word "const"] ts)
  let (a,t) ← TemporalConstruct.construct (← take [.eq] t)
  return (⟨k,a⟩,← take [.semi] t)

def times (k name : String) (ts : Tokens) : Option (Int × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word k,.dot,.word name,.comma] ts
  let (.integer n,t) ← TemporalText.Read.expected t | none
  return (n,← endTest t)

def expect (k : String) (ts : Tokens) : Option (Expectation × Tokens) := do
  if let some (e,t) := TemporalLeap.Parser.expect k ts then return (.standard e,t)
  let (h,t) ← times k "hour" ts
  let (m,t) ← times k "minute" t
  return (.hoursMinutes h m,t)

def resultName (arg : String) (b : Option Fixture) (ts : Tokens) : Option (String × Tokens) := do
  let (k,t) ← id (← take [.word "const"] ts)
  guard (arg ≠ k ∧ b.all (fun x => x.name != k) = true)
  return (k,← take [.eq] t)

def wrapper (arg : String) (ts : Tokens) : Option Tokens := do
  let time : List Runtime.Lexeme := [.word "plainTime",.colon,.word arg]
  let zone : List Runtime.Lexeme := [.word "timeZone",.colon,.str (ascii "UTC")]
  let t ← take [.lc] ts
  let t ← take (time ++ [.comma] ++ zone) t <|> take (zone ++ [.comma] ++ time) t
  take [.rc,.rp] t

def member (arg : String) (f : Family) (ts : Tokens) : Option (Site × Attempt × Tokens) := do
  let (name,t) ← word (← take [.dot] ts)
  let t ← take [.lp] t
  if name = "toZonedDateTime" then
    return (⟨f,.toZonedDateTime⟩,.plainTimeBag,← wrapper arg t)
  let methods : List TemporalInvalid.Op := [.equals,.since,.until,.withPlainTime,.toPlainDateTime]
  let op ← methods.find? fun op => op.name == name
  return (⟨f,op⟩,.receiver,← take [.word arg,.rp] t)

def request (arg : String) (b : Option Fixture) (ts : Tokens) :
    Option (Site × Attempt × Tokens) := do
  if let some (f,t) := family ts then
    if let some t := take [.dot,.word "from",.lp,.word arg,.rp] t then
      return (⟨f,.fromString⟩,.direct,t)
    let some ref := b | none
    let t ← take [.dot,.word "compare",.lp] t
    if let some t := take [.word arg,.comma,.word ref.name,.rp] t then
      return (⟨f,.compare⟩,.compare true .bound,t)
    let t ← take [.word ref.name,.comma,.word arg,.rp] t
    return (⟨f,.compare⟩,.compare false .bound,t)
  let some ref := b | none
  member arg ref.input.family (← take [.word ref.name] ts)

end Parser

end JsProof.Test262.TemporalEpoch
