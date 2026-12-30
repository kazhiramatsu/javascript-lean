import ObjectTemporalCalendarInputConvert
import Test262TemporalFuture
import Test262TemporalGetter
import Test262TemporalSlotGuard

/-!
Retain every argument before and after the calendar position. Calls on
instances carry a separate input for the single receiver. The program
distinguishes reassignment, two forms of iteration and repeated spreads.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

inductive Route where
  | ctor (family : Family) (left right : List Literal)
  | instanceCall (input : Input)
  deriving Lean.ToExpr

def Route.method : Route → Bool
  | .ctor .. => false
  | .instanceCall _ => true

def Route.site : Route → TemporalFuture.Program
  | .ctor f l r => ⟨f,.construct,none,[⟨.position l r,true⟩]⟩
  | .instanceCall x => ⟨x.family,.withCalendar,some x,[⟨.name,true⟩]⟩

def Route.args (v : V) : Route → List V
  | .ctor _ l r => literals l ++ v :: literals r
  | .instanceCall _ => [v]

inductive Script where
  | once (x : Text)
  | again (x y : Text)
  | bad (f : Fault) (rows : List Row)
  | values (data : List Text)
  | spread
  deriving Lean.ToExpr

structure Program where
  route : Route
  script : Script
  deriving Lean.ToExpr

def fails (method : Bool) (f : Fault) (row : Row) :=
  row.label.isSome && match row.sample with
  | .scalar (.text s) => decide (f = .range) && rejected method s
  | x => decide (f = .type) && TemporalCalendar.accepts true .type x

def legal (r : Route) : Script → Bool
  | .once x => usesISO r.method x
  | .again x y => usesISO r.method x && rejected r.method y
  | .bad f rows => !rows.isEmpty && decide (rows.length ≤ Arrays.maxLength) &&
    rows.all (fails r.method f)
  | .values xs => !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) &&
    xs.all (usesISO r.method)
  | .spread => match r with
    | .ctor f left [] => decide (left.length ≤ Arrays.maxLength) &&
      (Input.mk f left).evaluate.isSome
    | _ => false

def check (p : Program) :=
  TemporalFuture.check p.route.site &&
    TemporalGetter.registered "calendarId" (TemporalAPI.getters p.route.site.family.name) &&
    legal p.route p.script

structure Checked (p : Program) : Prop where
  site : TemporalFuture.Checked p.route.site
  registered : "calendarId" ∈ TemporalAPI.getters p.route.site.family.name
  legal : legal p.route p.script = true

theorem checked {p : Program} (h : check p = true) : Checked p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨TemporalFuture.checked h.1.1,TemporalGetter.member h.1.2,h.2⟩

end JsProof.Test262.TemporalCalendarInput
