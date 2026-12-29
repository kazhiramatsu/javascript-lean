import Test262TemporalFastProgram

/-!
Resolve helper names, formal parameters and local receivers. A reference
to the optional calendar parameter is legal only when it is bound. Parse
all result fields and the separate calendar assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)
open TemporalLex (word take family string arrow Reader endTest)
open TemporalInvalid (Fixture)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Parser

def ids := ["datetime","date","instant","plainDateTime","earlierDate","laterDate","sameDate"]

def name (ts : Tokens) : Option (String × Tokens) := do
  let (k,t) ← word ts
  guard (ids.contains k)
  return (k,t)

def outer : Nat → Scope → Tokens → Option (Scope × Tokens)
  | 0,_,_ => none
  | fuel+1,xs,ts => do
    if let some t := take [.word "const"] ts then
      let (k,t) ← name t
      guard (find k xs).isNone
      let (arg,t) ← TemporalConstruct.construct (← take [.eq] t)
      outer fuel (⟨k,arg⟩ :: xs) (← take [.semi] t)
    else return (xs.reverse,ts)

/-- When the second parameter is declared, it binds undefined. -/
def args (calendar : Bool) : Nat → Reader (List Literal)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let some t := take [.rp] ts then return ([],t)
    if calendar then
      if let some t := take [.word "calendar",.rp] ts then return ([.missing],t)
    let (lit,t) ← TemporalConstruct.literal ts
    if let some t := take [.rp] t then return ([lit],t)
    let (more,t) ← args calendar fuel (← take [.comma] t)
    return (lit::more,t)

structure Callback where
  helper : Helper
  param : String
  second : Bool

def head (xs : Scope) (ts : Tokens) : Option (Callback × Tokens) := do
  let (k,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let helpers : List Helper := [.split,.epoch,.midnight]
  let h ← helpers.find? fun a => a.name == k
  let (param,t) ← name (← take [.lp,.lp] t)
  guard (find param xs).isNone
  let second := take [.comma,.word "calendar"] t
  let t ← arrow (← take [.rp] (second.getD t))
  return (⟨h,param,second.isSome⟩,← take [.lc] t)

def localReceiver (xs : Scope) (c : Callback) (ts : Tokens) : Option (Fixture × Tokens) := do
  let (n,t) ← name (← take [.word "const"] ts)
  guard (n ≠ c.param ∧ (find n xs).isNone = true)
  let (f,t) ← family (← take [.eq,.word "new"] t)
  let (lits,t) ← args c.second 11 (← take [.lp] t)
  return (⟨n,⟨f,lits⟩⟩,← take [.semi] t)

def total (ts : Tokens) : Option (Assertion × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,.word "total",
    .lp,.lc,.word "unit",.colon,.str (ascii "nanoseconds"),.rc,.rp,.comma] ts
  let (.integer n,t) ← TemporalText.Read.expected t | none
  return (.total n,← endTest t)

def answer (ts : Tokens) : Option (Assertion × Tokens) := do
  let (a,t) ← TemporalLeap.Parser.expect "result" ts
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
      .word "calendarId",.comma] t then
    let (id,t) ← string t
    return (.standard a (some id),← endTest t)
  return (.standard a none,t)

end Parser

end JsProof.Test262.TemporalFast
