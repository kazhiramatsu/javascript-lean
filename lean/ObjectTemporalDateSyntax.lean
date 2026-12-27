import ObjectTemporalDigits

/-!
Extended dates, short month-days and year-months, and unambiguous wall
times. An offset must follow a time. All accepted fields are consumed.
The clock accepts either a consistently basic or an extended time.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.ISO
open Values

def year (xs : Text) : Option (Int × Text) := do
  if let some (neg,t) := sign xs then
    let (n,t) ← digits 6 0 t
    guard (!neg || n != 0)
    return ((if neg then -(n : Int) else n),t)
  let (n,t) ← digits 4 0 xs
  return (n,t)

def yearMonth (xs : Text) : Option ((Int × Nat) × Text) := do
  let (y,45::t) ← year xs | none
  let (m,t) ← two t
  return ((y,m),t)

def date (xs : Text) : Option (Date × Text) := do
  let ((y,m),45::t) ← yearMonth xs | none
  let (d,t) ← two t
  let value : Date := ⟨y,m,d⟩
  guard value.valid
  return (value,t)

def monthDay (xs : Text) : Option Date := do
  let t := match xs with
    | 45::45::t => t
    | _ => xs
  let (m,45::t) ← two t | none
  let (d,[]) ← two t | none
  let value : Date := ⟨1972,m,d⟩
  guard value.valid
  return value

structure Fields where
  date : Option Date := none
  time : Option Time := none
  offset : Offset := .absent
  deriving Repr, Lean.ToExpr

def timed (d : Option Date) (xs : Text) : Option Fields := do
  let (t,rest) ← clock true xs
  let off ← offset rest
  return ⟨d,some t,off⟩

def full (required : Bool) (xs : Text) : Option Fields := do
  let (d,t) ← date xs
  match t with
  | [] => if required then none else some {date := some d}
  | 84::rest | 116::rest | 32::rest => timed (some d) rest
  | _ => none

def timeOnly : Text → Option Fields
  | 84::xs | 116::xs => timed none xs
  | a::b::58::xs => timed none (a::b::58::xs)
  | _ => none

def fields (g : Goal) (xs : Text) : Option Fields :=
  match g with
  | .dateTime | .zonedDateTime => full false xs
  | .instant => full true xs
  | .time => timeOnly xs <|> full true xs
  | .monthDay => full false xs <|> do
    let md ← monthDay xs
    return {date := some md}
  | .yearMonth => full false xs <|> do
    let ((y,m),[]) ← yearMonth xs | none
    let d : Date := ⟨y,m,1⟩
    guard d.valid
    return {date := some d}

/-- UTC designators are rejected separately by inspectFor. For an
    Instant an explicit offset of some kind is obligatory. -/
def Fields.complete (f : Fields) (g : Goal) : Bool :=
  match g with
  | .time => f.time.isSome
  | .instant => f.date.isSome && f.time.isSome && decide (f.offset ≠ .absent)
  | _ => f.date.isSome

theorem no_offset_without_time {xs : Text} {d} {x : Nat} {rest}
    (hit : date xs = some (d,x::rest))
    (notT : x ≠ 84) (notLower : x ≠ 116) (notSpace : x ≠ 32) (req : Bool) :
    full req xs = none := by
  rw [full,hit]
  change (match x::rest with
    | [] => if req then none else some ({date := some d} : Fields)
    | 84::ys | 116::ys | 32::ys => timed (some d) ys
    | _ => none) = _
  split
  · next h => cases h
  · next h => exact False.elim (notT (List.cons.inj h).1)
  · next h => exact False.elim (notLower (List.cons.inj h).1)
  · next h => exact False.elim (notSpace (List.cons.inj h).1)
  · rfl

theorem instant_offset {f : Fields} (ok : f.complete .instant = true) :
    f.date.isSome = true ∧ f.time.isSome = true ∧ f.offset ≠ .absent := by
  simpa only [Fields.complete,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok

end JsProof.Objects.Temporal.ISO
