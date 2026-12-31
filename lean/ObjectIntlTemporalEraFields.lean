import ObjectIntlDatePlainLayout
import ObjectIntlDateAccess
import ObjectIntlDateConflictAccess

/-!
Temporal proposal §§15.4.1 and 15.6.1. An era option does not
count as a required date/time field. Add the conditional inheritance
of era to the ordinary component projection. Instant and a legacy Date
formatted by a default DateTimeFormat have different defaults.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalEra
open DatePlain (Shape)
open DateConflict (Field)
open Options (ascii)
open Values (Text)

inductive Kind where
  | plain (shape : Shape)
  | instant
  deriving Lean.ToExpr, Repr, DecidableEq

def kinds : List Kind :=
  [.plain .date,.plain .yearMonth,.plain .monthDay,.plain .time,.plain .dateTime,.instant]

def Kind.family : Kind → Temporal.Family
  | .plain s => s.family
  | .instant => .instant

def Kind.fields : Kind → List Field
  | .plain s => s.defaults
  | .instant => Shape.dateTime.defaults

def Kind.keep : Kind → Bool
  | .plain .monthDay | .plain .time => false
  | _ => true

def projected (s : Shape) (r : DatePlain.Request) : Option DatePlain.Request := do
  let p ← DatePlain.get s false r
  let carry := match s with
    | .date | .yearMonth | .dateTime => r.fields.filter (fun k => decide (k = .era))
    | .monthDay | .time => []
  return ⟨carry ++ p.fields,p.zone⟩

def request : DatePlain.Request := ⟨[.era],none⟩
def solve : Kind → Option DatePlain.Request
  | .plain s => projected s request
  | .instant => DatePlain.get .dateTime true request

def resolved (k : Kind) :=
  DatePlain.Request.mk (match k with
    | .plain _ => (if k.keep then [Field.era] else []) ++ k.fields
    | .instant => k.fields ++ [.era]) none

theorem defaults (k) : solve k = some (resolved k) := by
  cases k with
  | plain s => cases s <;> rfl
  | instant => rfl

theorem included (k) : (resolved k).fields.contains .era = k.keep := by
  cases k with
  | plain s => cases s <;> rfl
  | instant => rfl

theorem dateOnly : DatePlain.get .date true request =
    some ⟨[.year,.month,.day,.era],none⟩ := rfl

theorem localeString : DatePlain.get .dateTime true request = solve .instant := rfl

def bag (utc : Bool) : Digits.Access.Entries :=
  [("era",DateConflict.txt (ascii "narrow"))] ++
    if utc then [("timeZone",DateConflict.txt (ascii "UTC"))] else []

structure Initialized (utc : Bool) : Prop where
  visits : DateAccess.Visited (bag utc)
  value : Digits.Access.peek (Digits.Access.literal (bag utc)) "era" =
    DateConflict.txt (ascii "narrow")
  valid : DateConflict.Converted Field.era.rule (DateConflict.txt (ascii "narrow"))
  zone : Digits.Access.peek (Digits.Access.literal (bag utc)) "timeZone" =
    if utc then DateConflict.txt (ascii "UTC") else .undef
  receiver : ∀ a b h, DateAccess.Received a b h

theorem initialized (utc) : Initialized utc :=
  ⟨DateAccess.visited _,by cases utc <;> rfl, DateConflict.converted
    (x:=.string (ascii "narrow")) (by decide +kernel),by cases utc <;> rfl,DateAccess.received⟩

end JsProof.Objects.Intl.TemporalEra
