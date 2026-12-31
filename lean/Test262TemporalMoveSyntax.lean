import Test262TemporalBoundaryCreate

/-!
Calendar operands are either bound objects or freshly evaluated
expressions. A duration has one to four arguments. Missing arguments
default to zero. A property bag may specify a year, an era and era
year, a numeric month, or a month code including a leap month.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMove
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Expected Calendars At OptionAt)
open TemporalBoundary (Host Live Start Span)
open TemporalDay (Extension same grow)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)

abbrev Tokens := TemporalLex.Tokens

structure Context where
  p : Params
  sub : Bool
  deriving Lean.ToExpr

inductive Operand (α : Type) where
  | named (k : Key)
  | inlineValue (v : α)
  deriving Lean.ToExpr

structure Call where
  source : Operand Start
  byAmount : Operand Amount
  reject : Bool
  deriving Lean.ToExpr

inductive Mode where
  | fixed | declare | update
  deriving Lean.ToExpr

inductive Statement where
  | calendar
  | options
  | duration (k : Key) (d : Amount)
  | date (k : Key) (x : Start)
  | inspect (value : Operand Start) (e : Expected)
  | normal (call : Call) (e : Expected)
  | rejected (call : Call)
  | roundTrip (m : Mode) (source first second : Key) (e : Expected)
  deriving Lean.ToExpr

def scratch := key "calculatedStart"
def cal := key "calendar"
def policy := key "options"

namespace Parser
open TemporalLex (Reader take word family)
open TemporalMerge.Parser (number properties fixedClock)

def reference (ts : Tokens) : Option (Key × Tokens) := do
  let (name,t) ← word ts
  guard (Realm.scriptIdentifier name && !["Temporal","TemporalHelpers","assert","RangeError",
    "options","calendar","calculatedStart","undefined","eval","arguments"].contains name)
  return (key name,t)

def trailing (ts : Tokens) : Option (Int × Tokens) := do
  if let some u := take [.comma] ts then number u else some (0,ts)

def amount (ts : Tokens) : Option (Amount × Tokens) := do
  let (y,t) ← number (← take [.word "new",.word "Temporal",.dot,.word "Duration",.lp] ts)
  let (m,t) ← trailing t
  let (w,t) ← trailing t
  let (d,t) ← trailing t
  return (⟨y,m,w,d⟩,← take [.rp] t)

def close (ts : Tokens) : Option (Bool × Tokens) := do
  let opt := take [.comma,.word "options"] ts
  return (opt.isSome,← take [.rp] (opt.getD ts))

def dateFields (k : CalendarYear.Kind) (iso : Bool) (ts : Tokens) : Option (Start × Tokens) := do
  let (family,t) ← family ts
  guard (CalendarYear.ofFamily family = some k)
  let (fields,t) ← properties 7 {} (← take [.dot,.word "from",.lp,.lc] t)
  guard (fields.anyMonth && fields.day.isSome == (k != .yearMonth))
  let t ← if iso then do
      guard (!fields.anyEra && fields.year.isSome && fields.monthCode.isSome && fields.month.isNone)
      TemporalBoundary.Parser.closeISO k t
    else do
      take [.word "calendar",.rc] (← fixedClock k t)
  let (b,t) ← close t
  return (⟨fields,b⟩,t)

def date (k : CalendarYear.Kind) := dateFields k false

def dateFor (p : Params) := dateFields p.kind (decide (p.system = .iso))

def operand (read : Reader α) (ts : Tokens) : Option (Operand α × Tokens) := do
  if let some (v,t) := read ts then return (.inlineValue v,t)
  let (k,t) ← reference ts
  return (.named k,t)

def method (c : Context) := take [.dot,.word (TemporalBoundary.Parser.method c.sub),.lp]

def call (c : Context) (ts : Tokens) : Option (Call × Tokens) := do
  let (src,t) ← operand (dateFor c.p) ts
  let (d,t) ← operand amount (← method c t)
  let (reject,t) ← close t
  return (⟨src,d,reject⟩,t)

end Parser

end JsProof.Test262.TemporalMove
