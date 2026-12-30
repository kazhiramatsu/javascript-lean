import Test262IntlReceiverCallsClock
import Test262PromiseMethodLex

/-!
Read every assertion in order. Symbol and foreign service bindings
become visible after their declarations. Object literals and Date
receivers are fresh and distinct from the earlier pair of arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects


open PromiseMethod (take Reader)
abbrev Tokens := Runtime.Tokens

namespace Read
def prefixOf (a : API) : List JsProof.Test262.Runtime.Lexeme :=
  [.word "Intl",.dot,.word a.service.name,.dot,.word "prototype"]

def method (a : API) (ts : Tokens) :=
  take (prefixOf a ++ [.dot,.word a.name]) ts

def methodBinding (a : API) (ts : Tokens) : Option Tokens := do
  let t ← take [.word (if a.hasDates then "let" else "var"),.word a.name,.eq] ts
  take [.semi] (← method a t)

def service : List API → Reader API
  | [],_ => none
  | a::as',ts => match methodBinding a ts with
    | some rest => some (a,rest)
    | none => service as' ts

def date (name : String) : Reader Text := fun ts => do
  let ⟨.str s,_⟩::t ← take [.word "let",.word name,.eq,.word "new",.word "Date",.lp] ts | none
  return (s,← take [.rp,.semi] t)

def dates (a : API) : Reader Inputs := fun ts => do
  if !a.hasDates then return (none,ts)
  let (x,t) ← date "d1" ts
  let (y,t) ← date "d2" t
  return (some (x,y),t)

structure Bindings where
  sym : Option String := none
  foreign : Bool := false
  clock : Bool := false
  literal : Bool := false

def declare (a : API) (b : Bindings) (ts : Tokens) : Option (Bindings × Tokens) := do
  if let some rest := take [.word "var",.word "dtf",.eq,.word "new",.word "Intl",
      .dot,.word "DateTimeFormat",.lp,.rp,.semi] ts then
    guard (a = .displayResult ∧ b.foreign = false)
    return ({b with foreign := true},rest)
  let ⟨.word name,_⟩::t ← take [.word "var"] ts | none
  guard ((name = "s" ∨ name = "symbol") ∧ b.sym = none)
  let t ← take [.eq,.word "Symbol",.lp] t
  let t := match t with | ⟨.str _,_⟩::tail => tail | _ => t
  return ({b with sym:=some name},← take [.rp,.semi] t)

def scalar : Reader Target
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "true",_⟩::t => some (.truth true,t)
  | ⟨.word "false",_⟩::t => some (.truth false,t)
  | ⟨.number n,_⟩::t => some (.amount n,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | _ => none

def target (a : API) (b : Bindings) (ts : Tokens) : Option (Target × Tokens) := do
  if let some r := scalar ts then return r
  if let some t := take [.lc,.rc] ts then
    guard (!b.literal)
    return (.literal,t)
  if let some t := take [.word "new",.word "Date",.lp,.rp] ts then
    guard (!a.hasDates && !b.clock)
    return (.clock,t)
  if let some t := take [.word "Intl",.dot,.word a.service.name] ts then return (.ctor,t)
  let ⟨.word x,_⟩::t := ts | none
  if x = "Intl" then return (.names,t)
  if x = "dtf" ∧ b.foreign then return (.foreignDate,t)
  guard (b.sym = some x)
  return (.symbol,t)

def invoke (a : API) (b : Bindings) : Reader Attempt := fun ts => do
  if let some t := method a ts then
    return (⟨.property,.proto⟩,← take [.lp,.rp] t)
  let t ← take [.word a.name] ts
  if let some rest := take [.lp,.rp] t then return (⟨.local,.undef⟩,rest)
  let (x,t) ← target a b (← take [.dot,.word "call",.lp] t)
  let t ← if a.hasDates then take [.comma,.word "d1",.comma,.word "d2"] t else some t
  return (⟨.viaCall,x⟩,← take [.rp] t)

def trial (a : API) (b : Bindings) : Reader Attempt := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (x,t) ← invoke a b t
  guard (x.access = .viaCall ∨ a.hasDates = false)
  let ⟨.str _,_⟩::t ← take [.semi,.rc,.comma] t | none
  return (x,← take [.rp,.semi] t)

def series (a : API) : Nat → Bindings → Tokens → Option (List Attempt)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,b,ts => do
    if let some (b,t) := declare a b ts then return ← series a n b t
    let (x,t) ← trial a b ts
    let next := match x.receiver with
      | .clock => {b with clock:=true}
      | .literal => {b with literal:=true}
      | _ => b
    return x::(← series a n next t)

def direct (ts : Tokens) : Option Program := do
  let (a,t) ← service [.dateRange,.dateRangeParts,.dateParts,.displayResult] ts
  let (d,t) ← dates a t
  return .calls a d (← series a t.length {} t)
end Read
end JsProof.Test262.IntlReceiverCalls
