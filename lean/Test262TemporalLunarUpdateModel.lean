import Test262TemporalLunarDelta

/-!
Object.entries supplies the original bag. Each update uses the result of
the previous call as its receiver. A missing expected field denotes a
getter on the initial instance. The six time components default to zero.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarUpdate
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed dateFields bag allRead readAll build Built)
open TemporalDistance (Host)
open GeneratorMeta (ascii)
open Objects.Intl

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

structure Row where
  label : String
  start : Civil.Fields
  utc : Bool
  deriving Lean.ToExpr

def key (r : Row) := ascii r.label

def fields (p : Params) (r : Row) : Enumerate.Fields :=
  dateFields r.start ++ (if r.utc then [(ascii "timeZone",.primitive (.text (ascii "UTC")))] else []) ++
    [(ascii "calendar",.primitive (.text (ascii p.system.name)))]

inductive Part where
  | day | month | year
  deriving DecidableEq, Lean.ToExpr

def Part.name : Part → String
  | .day => "day"
  | .month => "month"
  | .year => "year"

def Part.target : Part → String
  | .day => "afterWithDay"
  | .month => "afterWithMonth"
  | .year => "afterWithYear"

def Part.update (part : Part) (n : Nat) : Civil.Fields :=
  match part with
  | .day => { day := some n }
  | .month => { month := some n }
  | .year => { year := some n }

structure Action where
  part : Part
  value : Nat
  year : Option Int
  month : Option (Nat × String)
  day : Option Nat
  deriving Lean.ToExpr

def Action.extra (a : Action) := a.part.update a.value

def midnight (k : CalendarYear.Kind) : Option Time :=
  match k with
  | .date | .yearMonth => none
  | .dateTime | .zoned => some {}

def Action.expected (a : Action) (p : Params) (first : View) : View :=
  let m := a.month.getD (first.month,first.monthCode)
  ⟨a.year.getD first.year,m.1,m.2,a.day,midnight p.kind,none⟩

structure Program where
  params : Params
  rows : List Row
  actions : List Action
  deriving Lean.ToExpr

end JsProof.Test262.TemporalLunarUpdate
