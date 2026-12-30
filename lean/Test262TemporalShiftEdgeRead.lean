import ObjectTemporalShiftEdgeArithmetic
import Test262TemporalDayEdge
import Test262TemporalMonthOverflow
import Test262TemporalTypesRead

/-!
Read the duration binding and optional policy before the call. An inline argument is a duration-like record. A second assertion must name the other receiver and negate the existing duration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge (Receiver Local locate Located located)
open Objects.Temporal.ShiftEdge (Failed fails failed)
open TemporalDayEdge (Expr Evaluates evaluated point pointValid)
open TemporalLex (take Reader word string arrow)
open TemporalDefault (Amount)
open TemporalMonthOverflow (signed)
open TemporalTypes (negateDuration)
open GeneratorMeta (key ascii V)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalDayEdge.lexAll

inductive Origin where
  | direct (expr : TemporalDayEdge.Expr) (zone : Text)
  | alias (max : TemporalDayEdge.Expr) (zone : Text)
  | convert (x : Input)
  | fromText (s : Text)
  deriving Lean.ToExpr

structure Binding where
  name : String
  source : Origin
  deriving Lean.ToExpr

inductive Args where
  | bound (name : String) (x : Input) (reject : Bool)
  | inlineFields (xs : TemporalTypes.Bag) (reject : Bool)
  deriving Lean.ToExpr

def Args.amount : Args → Amount
  | .bound _ x _ => .instanceOf x
  | .inlineFields xs _ => .record xs

def Args.rejects : Args → Bool
  | .bound _ _ reject | .inlineFields _ reject => reject

structure Program where
  first : Binding
  sub : Bool
  args : Args
  again : Option Binding
  deriving Lean.ToExpr

namespace Read

def tailZone (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.comma] ts)
  return (s,← take [.rp,.semi] t)

def origin : Reader Origin := fun ts => do
  if let some t := take [.word "new",.word "Temporal",.dot,.word "ZonedDateTime",.lp] ts then
    let (expr,t) ← TemporalDayEdge.expression t
    let (s,t) ← tailZone t
    return (.direct expr s,t)
  if let some t := take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "from",.lp] ts then
    let (s,t) ← string t
    return (.fromText s,← take [.rp,.semi] t)
  let (x,t) ← TemporalConstruct.construct ts
  guard (x.family = .date ∨ x.family = .dateTime)
  return (.convert x,← take [.dot,.word "toZonedDateTime",.lp,.str ISO.utcId,.rp,.semi] t)

def binding : Reader Binding := fun ts => do
  if let some t := take [.word "var",.word "nsMaxInstant",.eq] ts then
    let (max,t) ← TemporalDayEdge.expression t
    let (s,t) ← tailZone (← take [.semi,.word "var",.word "nsMinInstant",.eq,.minus,
      .word "nsMaxInstant",.semi,.word "var",.word "epochNs",.eq,.word "nsMinInstant",
      .semi,.word "var",.word "zdt",.eq,.word "new",.word "Temporal",.dot,
      .word "ZonedDateTime",.lp,.word "epochNs"] t)
    return (⟨"zdt",.alias max s⟩,t)
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["zdt","jan31","mar31","maxYear","minYear"].contains id)
  let (x,t) ← origin (← take [.eq] t)
  return (⟨id,x⟩,t)

def start (id : String) : Reader Bool := fun ts => do
  let (op,t) ← word (← take [.word id,.dot] (← arrow (← take
    [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts)))
  guard (op = "add" ∨ op = "subtract")
  return (decide (op = "subtract"),← take [.lp] t)

def policy (ts : Tokens) := take [.lc,.word "overflow",.colon,.str (ascii "reject"),.rc] ts

def close (ts : Tokens) := take [.rp,.rp,.semi] ts

def bound (a : Binding) (name : String) (ts : Tokens) : Option Program := do
  guard (name = "d" ∨ name = "duration")
  let (x,t) ← TemporalConstruct.construct (← take [.eq] ts)
  guard (x.family = .duration)
  let t ← take [.semi] t
  let (reject,t) ← if let some t := take [.word "const",.word "options",.eq] t then do
    pure (true,← take [.semi] (← policy t))
    else pure (false,t)
  let (sub,t) ← start a.name t
  let t ← close (← take (if reject then [.word name,.comma,.word "options"] else [.word name]) t)
  let arg := Args.bound name x reject
  if t.isEmpty then return ⟨a,sub,arg,none⟩
  guard (!reject)
  let (b,t) ← binding t
  guard (a.name ≠ b.name)
  let (other,t) ← start b.name t
  guard (other = sub)
  let [] ← close (← take [.word name,.dot,.word "negated",.lp,.rp] t) | none
  return ⟨a,sub,arg,some b⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← Read.binding ts
  if let some (id,t) := (take [.word "const"] t).bind word then
    return ← Read.bound a id t
  let (sub,t) ← Read.start a.name t
  let (xs,t) ← TemporalTypes.Read.literal t
  let (reject,t) ← if let some ts := take [.comma] t then do
    pure (true,← Read.policy ts) else pure (false,t)
  let [] ← Read.close t | none
  return ⟨a,sub,.inlineFields xs reject,none⟩

end JsProof.Test262.TemporalShiftEdge
