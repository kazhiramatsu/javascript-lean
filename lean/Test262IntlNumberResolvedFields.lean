import Test262IntlPluralPropertiesFields

/-!
Default NumberFormat output in a latn locale. Construct the complete
set of keys before observing its eleven-field projection. Unobserved
field values are arbitrary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberResolved
open Values Objects


open Objects.Intl
open Options (ascii field)
open Options.Record (string)
open ResultTable (Names Payload result own)
open GeneratorMeta (V num str)
open PrototypeTaint (Default)

open IntlPluralProperties (Requests member member_iff not_member defaultText probeLocale Matches)

inductive Probe where
  | locale | system | style | currency | currencyDisplay | integer | min | max | low | high | grouping
  deriving Repr, Lean.ToExpr, DecidableEq

def Probe.name : Probe → String
  | .locale => "locale"
  | .system => "numberingSystem"
  | .style => "style"
  | .grouping => "useGrouping"
  | .currency => "currency"
  | .currencyDisplay => "currencyDisplay"
  | .integer => "minimumIntegerDigits"
  | .min => "minimumFractionDigits"
  | .max => "maximumFractionDigits"
  | .low => "minimumSignificantDigits"
  | .high => "maximumSignificantDigits"

def Probe.expects (s : Text) : Probe → Option V
  | .locale => some (string s)
  | .system => some (str "latn")
  | .style => some (str "decimal")
  | .grouping => some (str "auto")
  | .integer => some (num 1)
  | .min => some (num 0)
  | .max => some (num 3)
  | _ => none

def order : List Probe :=
  [.locale,.system,.style,.currency,.currencyDisplay,.integer,.min,.max,.low,.high,.grouping]

def requests (s : Text) (xs : List Probe) : Requests :=
  xs.map fun key => (ascii key.name,key.expects s)

/-- The NumberFormat table has the same digit and compact presence predicates as
the blank PluralRules input, plus currency and unit fields filtered by style. -/
def names := ResultTable.Form.currency.layout.filter (PluralOrder.Cell.blank.present true)

def payload (s : Text) (rest : Payload) (k : Text) : V :=
  let digits := PluralOrder.Cell.parts .blank
  if k = ascii "locale" then string s
  else if k = ascii "numberingSystem" then str "latn"
  else if k = ascii "style" then defaultText "style" "decimal"
  else if k = ascii "useGrouping" then defaultText "useGrouping" "auto"
  else if k = ascii "minimumIntegerDigits" then num 1
  else if k = ascii "minimumFractionDigits" then num (digits.fraction.getD .decimal).low
  else if k = ascii "maximumFractionDigits" then num (digits.fraction.getD .decimal).high
  else rest k

def record (s : Text) (rest : Payload) := result (payload s rest) names

theorem shape (s : Text) (rest : Payload) (p : Probe) :
    (record s rest).own (field p.name) = (p.expects s).map Descriptor.fresh := by
  have here (k : Text) (mem : k ∈ names) :
      (record s rest).own (.string k) = some (.fresh (payload s rest k)) := own mem _
  have absent (k : Text) (miss : k ∉ names) :
      (record s rest).own (.string k) = none := PluralOrder.absent miss _
  cases p
  · exact here (ascii "locale") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "numberingSystem") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "style") (member_iff.mp (by kernel_rfl))
  · exact absent (ascii "currency") (not_member (by kernel_rfl))
  · exact absent (ascii "currencyDisplay") (not_member (by kernel_rfl))
  · exact here (ascii "minimumIntegerDigits") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "minimumFractionDigits") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "maximumFractionDigits") (member_iff.mp (by kernel_rfl))
  · exact absent (ascii "minimumSignificantDigits") (not_member (by kernel_rfl))
  · exact absent (ascii "maximumSignificantDigits") (not_member (by kernel_rfl))
  · exact here (ascii "useGrouping") (member_iff.mp (by kernel_rfl))

theorem eligible {s : Text} (ordinary : Default s) (p : Probe) {v} (valid : p.expects s = some v) :
    ∃ dummy, IntlProbeRecord.ProbeOK v dummy := by
  cases p <;> cases valid
  · exact ⟨_,probeLocale ordinary⟩
  · exact ⟨DataProbe.trial,rfl,by decide⟩
  · exact ⟨DataProbe.trial,rfl,by decide⟩
  · exact ⟨num 0,rfl,by decide⟩
  · exact ⟨num 1,rfl,by decide⟩
  · exact ⟨num 2,rfl,by decide⟩
  · exact ⟨DataProbe.trial,rfl,by decide⟩

theorem matchesRecord {s : Text} (ordinary : Default s) (rest : Payload) (xs : List Probe) :
    Matches (record s rest) (requests s xs) := by
  intro k v hit
  induction xs with
  | nil => cases hit
  | cons p ps ih =>
    cases hit with
    | head => exact ⟨shape s rest p,fun _ ok => eligible ordinary p ok⟩
    | tail _ later => exact ih later

theorem distinct (s : Text) : ((requests s order).map Prod.fst).Nodup := by
  change (order.map (fun p => ascii p.name)).Nodup
  exact ResultTable.unique (by kernel_rfl)
end JsProof.Test262.IntlNumberResolved
