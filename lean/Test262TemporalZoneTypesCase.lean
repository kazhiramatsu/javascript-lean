import Test262TemporalRelativeZone
import Test262TemporalZoneWrong

/-!
A common time zone argument can reach conversion through a nested
date record, a direct argument, a constructor or a formatting option.
Keep the receiving object and constructor arguments explicit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)

inductive Entry where
  | relative (method : Method)
  | zoned (op : TemporalZoneBag.Kind)
  | instantText | instantZoned | date | dateTime | replace | constructZoned
  deriving DecidableEq, Lean.ToExpr

def Entry.family : Entry → Family
  | .relative _ => .duration
  | .instantText | .instantZoned => .instant
  | .date => .date
  | .dateTime => .dateTime
  | _ => .zonedDateTime

def Entry.name : Entry → String
  | .relative m => m.site.op.name
  | .zoned k => k.op.name
  | .instantText => "toString"
  | .instantZoned => "toZonedDateTimeISO"
  | .date | .dateTime => "toZonedDateTime"
  | .replace => "withTimeZone"
  | .constructZoned => "ZonedDateTime"

def Entry.proto : Entry → Bool
  | .relative m => m.site.op.proto
  | .zoned k => k.op.proto
  | .constructZoned => false
  | _ => true

def Entry.target (b : Entry) : TemporalBuiltin.Target :=
  if b = .constructZoned then .ctor b.family.name else .method b.family.name b.proto b.name

def Entry.fixture (b : Entry) : Option Input :=
  match b with
  | .zoned .create | .constructZoned | .relative .compare => none
  | .relative _ => some TemporalRelativeZone.first
  | .instantText | .instantZoned => some ⟨.instant,[.big 0]⟩
  | .date | .dateTime => some ⟨b.family,[.integer 2000,.integer 5,.integer 2]⟩
  | _ => some ⟨.zonedDateTime,[.big 0,.text (ascii "UTC")]⟩

def Entry.point (b : Entry) : Point :=
  match b with
  | .relative _ => TemporalRelativeZone.duration TemporalRelativeZone.one
  | .instantText | .instantZoned => ⟨.instant 0,0⟩
  | .date => ⟨.date ⟨2000,5,2⟩,0⟩
  | .dateTime => ⟨.dateTime ⟨2000,5,2⟩ {},0⟩
  | _ => ⟨.zonedUTC 0,0⟩

structure Program where
  entry : Entry
  primitive : List Row
  other : List Row
  deriving Lean.ToExpr

def onlyEmpty : Sample → Bool
  | .scalar (.text s) => s.isEmpty
  | _ => true

def valid (d : Bool) (c : Row) := TemporalZoneWrong.valid d c && onlyEmpty c.sample

def acceptedRows (d : Bool) (rows : List Row) :=
  decide (0 < rows.length ∧ rows.length ≤ Arrays.maxLength) && rows.all (valid d)

def check (p : Program) :=
  acceptedRows true p.primitive && acceptedRows false p.other

theorem included (b : Entry) : b.target.Listed := by
  apply TemporalBuiltin.listed
  cases b <;> first | (rename_i arg; cases arg) | skip
  all_goals decide

theorem converted {b : Entry} {a : Input} (eq : b.fixture = some a) :
    TemporalRound.prepare a = some b.point := by
  cases b <;> first | (rename_i arg; cases arg) | skip
  all_goals cases eq <;> rfl

theorem family (b : Entry) : b.point.payload.family = b.family := by
  cases b <;> first | (rename_i arg; cases arg) | skip
  all_goals rfl

end JsProof.Test262.TemporalZoneTypes
