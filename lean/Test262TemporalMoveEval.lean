import Test262TemporalMoveRead

/-!
Sequential replay for date arithmetic. Every read checks the kind of
the initialized binding. A rejected result consumes a real RangeError
outcome. An unavailable calendar year leaves the execution undecided.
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

inductive Item where
  | calendar
  | options
  | date (v : DateValue)
  | duration (d : Amount)
  deriving Lean.ToExpr

inductive Scratch where
  | fresh | constant | variableCell
  deriving Lean.ToExpr

structure Store where
  refs : List (Key × Item) := []
  slot : Scratch := .fresh
  tested : Bool := false
  deriving Lean.ToExpr

def seek (q : Key) : List (Key × Item) → Option Item
  | [] => none
  | (k,x)::xs => if q = k then some x else seek q xs

def Store.insert (st : Store) (k : Key) (a : Item) : Store :=
  {st with refs := (k,a)::st.refs}

def ready (st : Store) : Bool → Bool
  | false => true
  | true => match seek policy st.refs with | some .options => true | _ => false

-- A property bag can name a positive day past the end of its month.
-- This bound applies while creating the receiver, before any duration
-- is added or subtracted. All other fields still pass through createDate.
def constrainDay (p : Params) (x : Start) : Option Fields := do
  guard (!x.reject)
  guard (decide (p.kind ≠ .yearMonth))
  let f := x.fields.prepare p.system.eras p.kind
  let year ← f.resolveYear p.system.eras
  let plan ← p.system.plan year
  let month ← f.resolveMonth plan
  let n ← CalendarMonth.width plan.widths (month - 1)
  let day ← x.fields.day
  guard (decide (0 < month ∧ 0 < n ∧ n < day))
  return {x.fields with day := some n}

def fromBag (p : Params) (x : Start) : Option DateValue :=
  match createDate p.system p.kind x.fields with
  | some v => some v
  | none => constrainDay p x >>= createDate p.system p.kind

def calendarReady (p : Params) (st : Store) : Bool :=
  if p.system = .iso then true else
    match seek cal st.refs with
    | some .calendar => true
    | _ => false

def make (c : Context) (st : Store) (x : Start) : Option DateValue := do
  guard (calendarReady c.p st)
  guard (ready st x.reject)
  fromBag c.p x

def storedDate (st : Store) (k : Key) : Option DateValue :=
  match seek k st.refs with | some (.date v) => some v | _ => none

def storedDuration (st : Store) (k : Key) : Option Amount :=
  match seek k st.refs with | some (.duration d) => some d | _ => none

def left (c : Context) (st : Store) : Operand Start → Option DateValue
  | .named k => storedDate st k
  | .inlineValue x => make c st x

def right (st : Store) : Operand Amount → Option Amount
  | .named k => storedDuration st k
  | .inlineValue d => if d.duration.valid then some d else none

def compute (c : Context) (st : Store) (x : Call) : Option Answer := do
  let v ← left c st x.source
  let d ← right st x.byAmount
  guard (ready st x.reject)
  Shift.perform c.p.system c.p.kind v d c.sub x.reject

def twice (c : Context) (st : Store) (src a b : Key) : Option DateValue := do
  let v ← storedDate st src
  let d ← storedDuration st a
  let .normal u ← Shift.perform c.p.system c.p.kind v d c.sub false | none
  let f ← storedDuration st b
  let .normal z ← Shift.perform c.p.system c.p.kind u f c.sub false | none
  return z

def change : Scratch → Mode → Option Scratch
  | .fresh,.fixed => some .constant
  | .fresh,.declare => some .variableCell
  | .variableCell,.update => some .variableCell
  | _,_ => none

def update (c : Context) (st : Store) : Statement → Option Store
  | .calendar => some (st.insert cal .calendar)
  | .options => some (st.insert policy .options)
  | .duration k d => do
    guard d.duration.valid
    return st.insert k (.duration d)
  | .date k x => do
    let v ← make c st x
    return st.insert k (.date v)
  | .inspect src e => do
    let v ← left c st src
    guard (e.ok c.p v)
    return {st with tested := true}
  | .normal call e => do
    let .normal v ← compute c st call | none
    guard (e.ok c.p v)
    return {st with tested := true}
  | .rejected call => do
    let .rangeError ← compute c st call | none
    return {st with tested := true}
  | .roundTrip m src a b e => do
    let y ← change st.slot m
    let v ← twice c st src a b
    guard (e.ok c.p v)
    return {st with slot := y, tested := true}

def run (c : Context) (st : Store) : List Statement → Option Store
  | [] => some st
  | h::t => do run c (← update c st h) t

def names : List Statement → List Key
  | [] => []
  | .calendar::t => cal :: names t
  | .options::t => policy :: names t
  | .date k _::t | .duration k _::t => k :: names t
  | .roundTrip .fixed .. :: t => scratch :: names t
  | _::t => names t

def hoist : List Statement → Bool
  | [] => false
  | .roundTrip .declare .. :: _ => true
  | _::t => hoist t

def globals (xs : List Statement) : List Key := if hoist xs then [scratch] else []

def separated (xs : List Statement) : Bool := TemporalDay.unique (globals xs ++ names xs)

def verify (c : Context) (xs : List Statement) : Bool :=
  separated xs && match run c {} xs with | some s => s.tested | none => false

end JsProof.Test262.TemporalMove
