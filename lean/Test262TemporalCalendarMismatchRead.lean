import Test262TemporalCalendarMismatchReject

/-!
Independent constructor arguments and source names are checked
before resolving a member. The assertion has one argument to the
difference method and no user-defined options.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Ready Enters MemberLookup)
open TemporalBuiltin (Bound bound)
open TemporalFuture (calendarIndex)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

structure Pair where
  left : Input
  right : Input
  since : Bool
  deriving Lean.ToExpr

def Pair.site (p : Pair) : Site :=
  ⟨p.left.family,if p.since then .since else .until⟩

def prefixName : Family → String
  | .date => "plainDate"
  | .yearMonth => "plainYearMonth"
  | _ => "instance"

def binding (ts : Tokens) : Option (String × Input × Tokens) := do
  let (name,t) ← word (← take [.word "const"] ts)
  let (x,t) ← TemporalConstruct.construct (← take [.eq] t)
  return (name,x,← take [.semi] t)

abbrev Program := Pair

def parse (ts : Tokens) : Option Program := do
  let (a,x,t) ← binding ts
  let (b,y,t) ← binding t
  guard (a = prefixName x.family ++ "1" ∧ b = prefixName x.family ++ "2")
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
  let (method,t) ← word (← take [.word a,.dot] (← TemporalLex.arrow t))
  guard (method = "since" ∨ method = "until")
  let [] ← take [.lp,.word b,.rp,.rp,.semi] t | none
  return ⟨x,y,decide (method = "since")⟩

def check (p : Pair) : Bool :=
  supported p.left.family && decide (p.left.family = p.right.family) &&
    p.site.target.admitted &&
    (readCalendar p.left).any (fun x => (readCalendar p.right).any (fun y =>
      decide (x.calendar ≠ y.calendar)))

structure Checked (p : Pair) (x y : Entry) : Prop where
  family : supported p.site.family = true
  listed : p.site.target.Listed
  left : Loaded p.left x
  right : Loaded p.right y
  second : p.right.family = p.site.family
  different : x.calendar ≠ y.calendar

theorem checked {p} (ok : check p = true) : ∃ x y, Checked p x y := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨f,eq⟩,listed⟩,ok⟩ := ok
  cases a : readCalendar p.left with
  | none => rw [a] at ok; cases ok
  | some x =>
    rw [a] at ok
    dsimp only [Option.any] at ok
    cases b : readCalendar p.right with
    | none => rw [b] at ok; cases ok
    | some y =>
      rw [b] at ok
      exact ⟨x,y,f,TemporalBuiltin.listed listed,loaded a,loaded b,eq.symm,of_decide_eq_true ok⟩

end JsProof.Test262.TemporalCalendarMismatch
