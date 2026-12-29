import ObjectTemporalCivilBound
import Test262TemporalMerge
import Test262GlobalNames

/-!
Read Scripts with shared calendar and overflow options. A call has
exactly one replacement field. The absence of the second argument
selects constrain. Both successful and throwing calls retain the
receiver identifier and the actual overflow policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalDay
open Objects.Temporal Objects.Temporal.Civil

open TemporalMerge (Params Expected)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

structure Trial where
  edit : Civil.Update
  reject : Bool
  expect : Option Expected
  deriving Repr, Lean.ToExpr

inductive Statement where
  | create (id : String) (fields : Fields)
  | test (id : String) (trial : Trial)
  deriving Repr, Lean.ToExpr

structure Program where
  params : Params
  statements : List Statement
  deriving Lean.ToExpr

def allowed (x : String) : Bool :=
  Realm.scriptIdentifier x &&
    !["options","calendar","Temporal","TemporalHelpers","eval","arguments","undefined"].contains x

namespace Parser
open TemporalLex (Reader take word name family string)
open TemporalMerge.Parser (properties fixedClock unsigned number monthCode helper expected)

def setup (ts : Tokens) : Option (Civil.System × Tokens) := do
  let (calendar,t) ← name (← take [.word "const",.word "calendar",.eq] ts)
  let s ← Civil.ofName calendar
  let (policy,t) ← name (← take [.semi,.word "const",.word "options",.eq,.lc,.word "overflow",.colon] t)
  guard (policy = "reject")
  return (s,← take [.rc,.semi] t)

def declaration (ts : Tokens) : Option ((CalendarYear.Kind × Statement) × Tokens) := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (allowed id)
  let (f,t) ← family (← take [.eq] t)
  let k ← CalendarYear.ofFamily f
  let (fields,t) ← properties 7 {} (← take [.dot,.word "from",.lp,.lc] t)
  guard (fields.year.isSome && fields.monthCode.isSome && fields.month.isNone && !fields.anyEra &&
    (fields.day.isNone == decide (k = .yearMonth)))
  let t ← fixedClock k t
  let t ← take [.word "calendar",.rc,.comma,.word "options",.rp,.semi] t
  return ((k,.create id fields),t)

def change (ts : Tokens) : Option (Civil.Update × Tokens) := do
  let (field,t) ← word (← take [.lc] ts)
  let t ← take [.colon] t
  match field with
  | "year" =>
    let (y,t) ← number t
    return (.year y,← take [.rc] t)
  | "monthCode" =>
    let (code,t) ← monthCode t
    return (.code code,← take [.rc] t)
  | "day" =>
    let (d,t) ← unsigned t
    guard (0 < d)
    return (.day d,← take [.rc] t)
  | _ => none

def call (ts : Tokens) : Option ((String × Civil.Update × Bool) × Tokens) := do
  let (id,t) ← word ts
  let (u,t) ← change (← take [.dot,.word "with",.lp] t)
  let policy := take [.comma,.word "options"] t
  return ((id,u,policy.isSome),← take [.rp] (policy.getD t))

def assertion (k : CalendarYear.Kind) (ts : Tokens) : Option (Statement × Tokens) := do
  if let some t := take [.word "TemporalHelpers",.dot,.word (helper k),.lp] ts then
    let ((id,u,b),t) ← call t
    let (e,t) ← expected k t
    return (.test id ⟨u,b,some e⟩,t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.word "function",.lp,.rp,.lc] ts
  let ((id,u,b),t) ← call t
  let (_,t) ← string (← take [.semi,.rc,.comma] t)
  return (.test id ⟨u,b,none⟩,← take [.rp,.semi] t)

def next (k : CalendarYear.Kind) (ts : Tokens) : Option (Statement × Tokens) := do
  if (take [.word "const"] ts).isSome then
    let ((j,s),t) ← declaration ts
    guard (j = k)
    return (s,t)
  assertion k ts

def statements (k : CalendarYear.Kind) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (s,t) ← next k ts
    return s :: (← statements k fuel t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Parser.setup ts
  let ((k,x),t) ← Parser.declaration t
  let rest ← Parser.statements k 80 t
  guard (rest.any fun a => match a with | .test .. => true | _ => false)
  return ⟨⟨s,k⟩,x::rest⟩

end JsProof.Test262.TemporalDay
