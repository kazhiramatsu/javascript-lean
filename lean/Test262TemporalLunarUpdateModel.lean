import Test262TemporalLunarDelta
import ObjectGlobalBindingRules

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
  scriptVar : Bool
  part : Part
  value : Nat
  year : Option Int
  month : Option (Nat × String)
  day : Option Nat
  deriving Lean.ToExpr

def Action.binding (a : Action) := GeneratorMeta.key a.part.target

open TopLevel

/-- A var slot already exists when the loop executes, even on the
first iteration (old = undefined). A block constant is initialized in
the fresh lexical environment of the current iteration. -/
def Bound (a : Action) (j : ObjectId) :=
  ∀ (strict : Bool) (env : Env), find a.binding env.locals = none →
    if a.scriptVar then
      ∀ old, ∃ out, (globalWrite env a.binding old).assign (.script strict) a.binding (.object j) =
        some out ∧ out.read (.script strict) a.binding = some (.object j) ∧
        out.target.own a.binding = some (varProperty (.object j))
    else
      ∃ out, (env.push a.binding Kind.constant.initial).initialize a.binding (.object j) = some out ∧
        out.read (.script strict) a.binding = some (.object j) ∧ out.target = env.target

theorem bound (a : Action) (j : ObjectId) : Bound a j := by
  intro strict env missing
  split
  · intro old
    refine ⟨_,assign_script missing strict old (.object j),?_,?_⟩
    · exact read_script (env:=globalWrite env a.binding old) missing strict _
    · exact Object.own_put ..
  · exact ⟨_,initialize_head env a.binding (.object j) false,read_head ..,rfl⟩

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
