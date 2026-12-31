import Test262TemporalDay
import Test262TemporalInfinityLex
import ObjectTemporalCivilShift

/-!
An ordered duration table and an ordered table of initial dates.
Declarations and array entries must agree, including identity and
order. The nested loop has a closed set of additional bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)

abbrev Tokens := TemporalLex.Tokens

structure Start where
  fields : Fields
  reject : Bool
  deriving Lean.ToExpr

structure Program where
  params : Params
  sub : Bool
  durations : List (String × Amount)
  dates : List (String × Start)
  deriving Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'!'::'='::'='::t => do
    return ⟨.js (.word "#notEqual"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'`'::t => do
    let (s,t) ← TemporalInfinity.template [] t
    return ⟨.js (.word (TemporalInfinity.mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "syntax" "unsupported calendar arithmetic token"

def reserved :=
  ["options","calendar","durations","dates","duration","start","end","startYesterday",
   "endYesterday","endYesterdayNextDay","endReverse","startReverse","startReverseNextDay",
   "Temporal","TemporalHelpers","Math","assert","eval","arguments","undefined"]

namespace Parser
open TemporalLex (Reader take word family)
open TemporalMerge.Parser (number properties fixedClock)

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word (← take [.word "const"] ts)
  guard (Realm.scriptIdentifier x && !reserved.contains x)
  return (x,← take [.eq] t)

def duration (ts : Tokens) : Option ((String × Amount) × Tokens) := do
  let (id,t) ← binding ts
  let t ← take [.word "new",.word "Temporal",.dot,.word "Duration",.lp,.number 0,.comma] t
  let (n,t) ← number t
  return ((id,{months:=n}),← take [.rp,.semi] t)

/-- Bare ISO date bags have no calendar shorthand, including after a
    clock or zone. Consume the closing brace here in all three cases. -/
def closeISO (k : CalendarYear.Kind) (ts : Tokens) : Option Tokens := do
  if k = .date then return ← take [.rc] ts
  let t ← take [.word "hour",.colon,.number 12,.comma,.word "minute",.colon,.number 34] ts
  if k = .dateTime then return ← take [.rc] t
  guard (k = .zoned)
  let (z,t) ← TemporalLex.name (← take [.comma,.word "timeZone",.colon] t)
  guard (z = "UTC")
  take [.rc] t

def date (s : Civil.System) (k : CalendarYear.Kind) (ts : Tokens) : Option ((String × Start) × Tokens) := do
  let (id,t) ← binding ts
  let (f,t) ← family t
  guard (CalendarYear.ofFamily f = some k)
  let (input,t) ← properties 7 {} (← take [.dot,.word "from",.lp,.lc] t)
  guard (input.year.isSome && input.monthCode.isSome && input.month.isNone &&
    !input.anyEra && input.day == some 1)
  let t ← if s = .iso then closeISO k t else do
    take [.word "calendar",.rc] (← fixedClock k t)
  let opts := take [.comma,.word "options"] t
  return ((id,⟨input,opts.isSome⟩),← take [.rp,.semi] (opts.getD t))

def entries : List (String × α) → Tokens → Option Tokens
  | [],ts => take [.rb,.semi] ts
  | [(x,_)],ts => do
    let ts ← take [.word x] ts
    take [.rb,.semi] ((take [.comma] ts).getD ts)
  | (x,_)::xs,ts => do
    entries xs (← take [.word x,.comma] ts)

def many (read : Reader (String × α)) : Nat → Reader (List (String × α))
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some (item,t) := read ts then
      let (rest,t) ← many read n t
      return (item::rest,t)
    return ([],ts)

def table (id : String) (read : Reader (String × α)) (ts : Tokens) :
    Option (List (String × α) × Tokens) := do
  let (xs,t) ← many read 17 ts
  guard (!xs.isEmpty)
  let t ← take [.word "const",.word id,.eq,.lb] t
  return (xs,← entries xs t)

end Parser

end JsProof.Test262.TemporalBoundary
