import ObjectIntlTemporalOverlapClock

/-!
A formatting request is keyed by the matched recipe and the local
readings of just those fields. All schemas below are for the English
short date and long time style projections. Conditions on localized
rendering belong to the output contract and are not used in projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalOverlap
open Dates (Parts)
open Temporal (Payload)
open DateConflict (Field)

def civilDate (d : Temporal.Date) : Parts :=
  {year:=d.year,month:=(d.month : Int)-1,day:=d.day,hour:=12}

def withTime (d : Parts) (t : Temporal.Time) : Parts :=
  {d with hour:=t.hour,minute:=t.minute,second:=t.second,ms:=t.millisecond}

def wall : Payload → Option Parts
  | .date d | .yearMonth d | .monthDay d => some (civilDate d)
  | .dateTime d t => some (withTime (civilDate d) t)
  | .time t => some (withTime {year:=1970,month:=0} t)
  | _ => none

theorem wallClock (s : DatePlain.Shape) :
    wall (value (.plain s)) = some (atTime (.plain s)) := by cases s <;> rfl

structure Request where
  plan : Plan
  readings : List Int
  deriving Repr, DecidableEq, Lean.ToExpr

def request (p : Parts) (a : Plan) : Request := ⟨a,stamp p a⟩
def full (s : Setting) : Request := request localTime (initial s)
def target (s : Setting) (k : Subject) := (project s k).map (request (atTime k))

theorem associated {k s} {p : Plan} (valid : project s k = some p) :
    target s k = some (request localTime p) := by
  rw [target,valid,Option.map_some,request,aligned valid]
  rfl

def unzonedRequest := request localTime ⟨.rematch .long,[.period,.hour,.minute,.second]⟩
def yearMonthRequest := request localTime ⟨.rematch .short,[.year,.month]⟩
def monthDayRequest := request localTime ⟨.rematch .short,[.month,.day]⟩

inductive Reference where
  | date (s : Setting)
  | wallTime
  deriving Repr, Lean.ToExpr, DecidableEq

def Reference.point : Reference → Request
  | .date s => full s
  | .wallTime => unzonedRequest

def reference (s : Setting) (k : Subject) : Reference :=
  match s,k with
  | .long,.plain .time => .wallTime
  | .combined,.plain .time => .date .hour
  | .combined,.plain .date | .combined,.plain .monthDay |
    .combined,.plain .yearMonth => .date .month
  | _,_ => .date s

theorem plainTime : target .long (.plain .dateTime) = some Reference.wallTime.point := rfl

def contrast (x y : Request) :=
  (x = yearMonthRequest ∧ y = full .short) ∨
  (x = monthDayRequest ∧ y = full .short) ∨
  (x = unzonedRequest ∧ y = full .long)

theorem complete (s : Setting) (k : Subject) : target s k = none ∨
    target s k = some (reference s k).point ∨
    ∃ a, target s k = some a ∧ contrast a (reference s k).point := by
  cases k with
  | instant => cases s <;> exact .inr (.inl rfl)
  | plain shape =>
    cases s <;> cases shape <;> first
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr ⟨_,rfl,.inl ⟨rfl,rfl⟩⟩)
      | exact .inr (.inr ⟨_,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩)
      | exact .inr (.inr ⟨_,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩)

end JsProof.Objects.Intl.TemporalOverlap
