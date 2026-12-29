import Test262TemporalLeapProgram

/-!
Read the actual constructor and both operands in source order. An identifier
referring to UTC is available only after its immutable declaration. BigInt
separators must lie between digits. Options are decoded at each call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)
open TemporalLex (word take arrow string family Reader endTest)
open TemporalText.Read (many)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Parser

def natural : Reader Nat
  | ⟨.js (.number n),_⟩::t => some (n,t)
  | _ => none

def field (k : String) (ts : Tokens) : Option (Nat × Tokens) := do
  natural (← take [.comma,.word k,.colon] ts)

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some (s,t) := string ts then return (.text s,← take [.semi] t)
  let (y,t) ← natural (← take [.lc,.word "year",.colon] ts)
  let (m,t) ← field "month" t
  let (d,t) ← field "day" t
  let (h,t) ← field "hour" t
  let (mi,t) ← field "minute" t
  let (s,t) ← field "second" t
  return (.fields ⟨y,m,d,h,mi,s⟩,← take [.rc,.semi] t)

def binding (ts : Tokens) : Option (Option Fixture × Tokens) := do
  if let some t := take [.word "const",.word "timeZone",.eq,.str (ascii "UTC"),.semi] ts then
    let t ← take [.word "const",.word "instance",.eq,.word "new"] t
    let (f,t) ← family t
    guard (f = .zonedDateTime)
    let (.big n,t) ← TemporalConstruct.literal (← take [.lp] t) | none
    let t ← take [.comma,.word "timeZone",.rp,.semi] t
    return (some ⟨"instance",⟨f,[.big n,.text (ascii "UTC")]⟩⟩,t)
  if let some t := take [.word "const"] ts then
    let (name,t) ← word t
    if name = "arg" then return (none,ts)
    guard (name = "other" ∨ name = "datetime" ∨ name = "instance")
    let (a,t) ← TemporalConstruct.construct (← take [.eq] t)
    return (some ⟨name,a⟩,← take [.semi] t)
  return (none,ts)

def other (b : Option Fixture) (ts : Tokens) : Option (Operand × Tokens) := do
  if let some ref := b then
    if let some t := take [.word ref.name] ts then return (.bound,t)
  let (a,t) ← TemporalConstruct.construct ts
  return (.fresh a,t)

def compare (b : Option Fixture) (ts : Tokens) : Option (Attempt × Tokens) := do
  if let some t := take [.word "arg",.comma] ts then
    let (a,t) ← other b t
    return (.compare true a,← take [.rp] t)
  let (a,t) ← other b ts
  return (.compare false a,← take [.comma,.word "arg",.rp] t)

structure Request where
  site : Site
  reject : Bool
  attempt : Attempt

def request (b : Option Fixture) (ts : Tokens) : Option (Request × Tokens) := do
  if let some (f,t) := family ts then
    if let some t := take [.dot,.word "compare",.lp] t then
      let (x,t) ← compare b t
      return (⟨⟨f,.compare⟩,false,x⟩,t)
    let t ← take [.dot,.word "from",.lp,.word "arg"] t
    if let some t := take [.rp] t then return (⟨⟨f,.fromString⟩,false,.direct⟩,t)
    let t ← take [.comma,.lc,.word "overflow",.colon,.str (ascii "reject"),.rc,.rp] t
    return (⟨⟨f,.fromString⟩,true,.direct⟩,t)
  let some ref := b | none
  let (method,t) ← word (← take [.word ref.name,.dot] ts)
  let t ← take [.lp] t
  if method = "toZonedDateTime" then
    let t ← take [.lc,.word "plainTime",.colon,.word "arg",.comma,.word "timeZone",.colon,
      .str (ascii "UTC"),.rc,.rp] t
    return (⟨⟨ref.input.family,.toZonedDateTime⟩,false,.plainTimeBag⟩,t)
  let operations : List TemporalInvalid.Op := [.equals,.since,.until,.withPlainTime,.toPlainDateTime]
  let op ← operations.find? fun op => op.name == method
  return (⟨⟨ref.input.family,op⟩,false,.receiver⟩,← take [.word "arg",.rp] t)

end Parser

end JsProof.Test262.TemporalLeap
