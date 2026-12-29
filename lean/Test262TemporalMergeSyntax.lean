import ObjectTemporalCivilRead
import Test262TemporalLex

/-!
Source grammar for ordinary property bags passed to Temporal.from
and with. Read the actual numeric fields and month codes. Only the
date fields are replaceable. The optional clock and zone are fixed
when constructing the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

structure Expected where
  view : View
  deriveDay : Bool
  deriving Repr, Lean.ToExpr

inductive Trial where
  | normal (extra : Fields) (expect : Expected)
  | throws (extra : Fields)
  deriving Repr, Lean.ToExpr

/-- The receiver family and calendar determine the intrinsics and reads.
They are shared by all statements in both property-bag clients. -/
structure Params where
  system : Civil.System
  kind : CalendarYear.Kind
  deriving Lean.ToExpr

structure Program where
  system : Civil.System
  kind : CalendarYear.Kind
  receiver : String
  input : Fields
  initial : Expected
  trials : List Trial
  deriving Lean.ToExpr

def Program.params (p : Program) : Params := ⟨p.system,p.kind⟩

namespace Parser
open TemporalLex (Reader take word name family string)

def unsigned : Reader Nat
  | ⟨.js (.number n),_⟩::ts => if n ≤ 100000 then some (n,ts) else none
  | _ => none

def number (ts : Tokens) : Option (Int × Tokens) := do
  if let some t := take [.minus] ts then
    let (n,t) ← unsigned t
    guard (n ≠ 0)
    return (-↑n,t)
  let (n,t) ← unsigned ts
  return (n,t)

def monthCode (ts : Tokens) : Option (Code × Tokens) := do
  let (str,t) ← string ts
  let 77::a::b::rest := str | none
  guard (48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 ∧ (rest = [] ∨ rest = [76]))
  let n := (a-48)*10 + (b-48)
  guard (1 ≤ n ∧ n ≤ 13)
  return (⟨n,!rest.isEmpty⟩,t)

def update (key : String) (f : Fields) (ts : Tokens) : Option (Fields × Tokens) := do
  match key with
  | "year" =>
    guard f.year.isNone
    let (y,t) ← number ts
    return ({f with year := some y},t)
  | "month" =>
    guard f.month.isNone
    let (m,t) ← unsigned ts
    guard (0 < m)
    return ({f with month := some m},t)
  | "monthCode" =>
    guard f.monthCode.isNone
    let (c,t) ← monthCode ts
    return ({f with monthCode := some c},t)
  | "day" =>
    guard f.day.isNone
    let (d,t) ← unsigned ts
    guard (0 < d)
    return ({f with day := some d},t)
  | "era" =>
    guard f.era.isNone
    let (a,t) ← name ts
    return ({f with era := some a},t)
  | "eraYear" =>
    guard f.eraYear.isNone
    let (y,t) ← number ts
    return ({f with eraYear := some y},t)
  | _ => none

def properties : Nat → Fields → Reader Fields
  | 0,_,_ => none
  | fuel+1,f,ts => do
    let (key,t) ← word ts
    if key = "calendar" ∨ key = "hour" then return (f,ts)
    let (f,t) ← update key f (← take [.colon] t)
    if (take [.rc] t).isSome then return (f,t)
    properties fuel f (← take [.comma] t)

def partialBag (ts : Tokens) : Option (Fields × Tokens) := do
  let (f,t) ← properties 7 {} (← take [.lc] ts)
  return (f,← take [.rc] t)

def fixedClock (k : CalendarYear.Kind) (ts : Tokens) : Option Tokens := do
  if k = .date ∨ k = .yearMonth then return ts
  let t ← take [.word "hour",.colon,.number 12,.comma,.word "minute",.colon,.number 34,.comma] ts
  if k ≠ .zoned then return t
  let (zone,t) ← name (← take [.word "timeZone",.colon] t)
  guard (zone = "UTC")
  take [.comma] t

def start (ts : Tokens) :
    Option ((String × CalendarYear.Kind × Civil.System × Fields) × Tokens) := do
  let (option,t) ← name (← take [.word "const",.word "options",.eq,.lc,.word "overflow",.colon] ts)
  guard (option = "reject")
  let (id,t) ← word (← take [.rc,.semi,.word "const"] t)
  guard (id = "instance" ∨ id = "lastDayOfShowa")
  let (family,t) ← family (← take [.eq] t)
  let k ← CalendarYear.ofFamily family
  let (input,t) ← properties 7 {} (← take [.dot,.word "from",.lp,.lc] t)
  let t ← fixedClock k t
  let (cal,t) ← name (← take [.word "calendar",.colon] t)
  let s ← Civil.ofName cal
  return ((id,k,s,input),← take [.rc,.comma,.word "options",.rp,.semi] t)

end Parser
end JsProof.Test262.TemporalMerge
