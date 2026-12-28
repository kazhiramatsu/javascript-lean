import Test262TemporalStringOptionSyntax

/-!
Recognize the two arrows separately, including the line terminator
restriction. Require a matching property shorthand, exact argument
order, the complete result assertion and the final statement end.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll
open TemporalLex (take word string arrow Reader)
open TemporalOptions.Read (target binding)

namespace Read

def field (x : Text) : Option Field :=
  ([.smallestUnit,.roundingMode,.largestUnit,.calendarName,.offset,.timeZoneName,.unit,.overflow,.disambiguation] : List Field).find? (fun k => ascii k.name == x)

def bag (k : Field) (ts : Tokens) : Option (CoerceOption.Bag × Tokens) := do
  let t ← take [.lc] ts
  let (unit,t) ← if let some t := take [.word "smallestUnit",.colon] t then do
      let (x,t) ← string t
      pure (some x,← take [.comma] t)
    else pure (none,t)
  return (⟨k,unit⟩,← take [.word k.name,.rc,.rp] t)

def argument (a : Fixture) (ts : Tokens) : Option (InputArg × Tokens) := do
  let t ← take [.word a.name,.dot] ts
  if let some t := take [.word "toZonedDateTime",.lp,.str (ascii "UTC"),.comma] t then
    return (.utc,t)
  let (name,t) ← word (← take [.word "with",.lp,.lc] t)
  let k ← TemporalTypes.part name
  let ⟨.js (.number n),_⟩::t ← take [.colon] t | none
  return (.fields k n,← take [.rc,.comma] t)

def method (a : Fixture) (b : Option Fixture) (ts : Tokens) :
    Option (Bool × TemporalInvalid.Op × Tokens) := do
  if let some y := b then
    if let some (name,t) := (take [.word a.name,.dot] ts).bind word then
      if name = "add" ∨ name = "subtract" then
        guard (a.name ≠ y.name)
        let t ← take [.lp,.word y.name,.comma] t
        return (true,if name = "add" then .add else .subtract,t)
  target a b ts

def fields (t : Tokens) : Option (Expected × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
      .word "epochNanoseconds",.comma] t then
    let (.big n,t) ← TemporalConstruct.literal t | none
    return (.epoch n,t)
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] t)
  let h ← ([.date,.dateTime,.yearMonth,.monthDay,.time] : List TemporalHelpers.Helper).find?
    (fun h => h.name == name)
  let (xs,t) ← TemporalText.Read.many h.arity (← take [.lp,.word "result"] t)
  return (.components h xs,t)

def answer (a : Option Fixture) (first : Bool) (op : TemporalInvalid.Op) (ts : Tokens) :
    Option (Test × Tokens) := do
  let t ← arrow (← take [.comma,.lp,.word "result",.comma,.word "descr",.rp] ts)
  if let some b := a then
    if op = .add ∨ op = .subtract then
      let (out,t) ← fields t
      return (.add b.input (decide (op = .subtract)) out,t)
    guard (op = .since ∨ op = .until)
    let t ← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp,.word "result"] t
    let (xs,t) ← TemporalText.Read.many 10 t
    return (.pair b.input first (decide (op = .since)) xs,t)
  if op = .stringify ∨ op = .total then
    let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.comma] t
    if op = .stringify then
      let (s,t) ← string t
      return (.display s,t)
    let (.integer z,t) ← TemporalText.Read.expected t | none
    return (.total z,t)
  guard (op = .round)
  if let some t := take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp,.word "result"] t then
    let (xs,t) ← TemporalText.Read.many 10 t
    return (.period xs,t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
      .word "epochNanoseconds",.comma] t then
    let (.big n,t) ← TemporalConstruct.literal t | none
    return (.round .epoch (.epoch n),t)
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] t)
  let h ← ([.time,.dateTime] : List TemporalHelpers.Helper).find? (fun h => h.name == name)
  let (xs,t) ← TemporalText.Read.many h.arity (← take [.lp,.word "result"] t)
  return (.round (if h = .time then .time else .dateTime) (.fields xs),t)

end Read

def helper (ts : Tokens) : Option Program := do
  let (a,t) ← binding ts
  let more := binding t
  let b := more.map Prod.fst
  let t := (more.map Prod.snd).getD t
  let (name,t) ← string (← take [.word "TemporalHelpers",.dot,
    .word "checkStringOptionWrongType",.lp] t)
  let k ← Read.field name
  let (x,t) ← string (← take [.comma] t)
  let t ← arrow (← take [.comma,.lp,.word k.name,.rp] t)
  if b.isNone then
    if let some (arg,t) := Read.argument a t then
      let (bag,t) ← Read.bag k t
      let t ← arrow (← take [.comma,.lp,.word "result",.comma,.word "descr",.rp] t)
      let (exp,t) ← Read.fields t
      let [] ← take [.comma,.word "descr",.rp,.comma,.rp,.semi] t | none
      return ⟨a.input,.change arg exp,bag,x⟩
  let (first,op,t) ← Read.method a b t
  let (bag,t) ← Read.bag k t
  let (test,t) ← Read.answer b first op t
  let [] ← take [.comma,.word "descr",.rp,.comma,.rp,.semi] t | none
  return ⟨a.input,test,bag,x⟩

end JsProof.Test262.TemporalStringOption
