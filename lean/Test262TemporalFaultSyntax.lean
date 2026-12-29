import Test262TemporalMerge
import ObjectTemporalCivilFault
import ObjectTemporalRegion

/-!
Parsed records distinguish omitted properties from own undefined.
There are no computed names, spreads or user-defined conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalFault
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Realm Live)
open TemporalTypes (Part Atom)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

inductive Zone where
  | utc | tokyo
  deriving DecidableEq, Lean.ToExpr

def Zone.name : Zone → String
  | .utc => "UTC"
  | .tokyo => "Asia/Tokyo"

def Zone.offset : Zone → Nat
  | .utc => 0
  | .tokyo => 9

structure Input where
  fields : Fields := {}
  calendar : Option Civil.System := none
  zone : Option Zone := none
  hour : Option Nat := none
  explicit : Option Part := none
  deriving Lean.ToExpr

structure Trial where
  bag : Input
  reject : Bool
  expected : Civil.Fault.Class
  deriving Lean.ToExpr

structure Program where
  params : Params
  initial : Option Input
  trials : List Trial
  deriving Lean.ToExpr

def receiver : CalendarYear.Kind → String
  | .date => "plainDate"
  | .dateTime => "plainDateTime"
  | .yearMonth => "plainYearMonth"
  | .zoned => "zonedDateTime"

namespace Parser
open TemporalLex (take word name Reader)

def assign (b : Input) (key : String) (ts : Tokens) : Option (Input × Tokens) := do
  if let some t := take [.word "undefined"] ts then
    guard b.explicit.isNone
    guard (["year","month","monthCode","eraYear"].contains key)
    let k ← TemporalTypes.part key
    return ({b with explicit := some k},t)
  match key with
  | "calendar" =>
    let (s,t) ← name ts
    let c ← Civil.ofName s
    guard (s = c.name)
    return ({b with calendar := some c},t)
  | "timeZone" =>
    let (s,t) ← name ts
    let z ← match s with
      | "UTC" => some Zone.utc
      | "Asia/Tokyo" => some Zone.tokyo
      | _ => none
    return ({b with zone := some z},t)
  | "hour" =>
    let (n,t) ← TemporalMerge.Parser.unsigned ts
    guard (n < 24)
    return ({b with hour := some n},t)
  | _ =>
    let (f,t) ← TemporalMerge.Parser.update key b.fields ts
    return ({b with fields := f},t)

def entries : Nat → List String → Input → Reader Input
  | 0,_,_,_ => none
  | fuel+1,seen,b,ts => do
    let (key,t) ← word ts
    guard (!seen.contains key)
    let (out,t) ← assign b key (← take [.colon] t)
    if let some t := take [.rc] t then return (out,t)
    entries fuel (key::seen) out (← take [.comma] t)

def bag (ts : Tokens) : Option (Input × Tokens) := do
  entries 9 [] {} (← take [.lc] ts)

def factory (ts : Tokens) : Option ((Params × Input) × Tokens) := do
  let (f,t) ← TemporalLex.family ts
  let k ← CalendarYear.ofFamily f
  let (b,t) ← bag (← take [.dot,.word "from",.lp] t)
  let s ← b.calendar
  return ((⟨s,k⟩,b),t)

end Parser

end JsProof.Test262.TemporalFault
