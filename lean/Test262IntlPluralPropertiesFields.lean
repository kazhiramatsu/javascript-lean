import ObjectIntlOptionsProjectedFields
import Test262IntlPluralPropertiesProbe
import ObjectIntlPrototypeTaintLanguage
import ObjectIntlPluralOrder
import Test262Reflexivity

/-!
Default PluralRules returns the standard notation and ordinary decimal settings. Project the observable fields from Table 32. Unobserved host payloads are arbitrary, including the identity and contents of the pluralCategories array.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralProperties
open Values Objects


open Objects.Intl
open Options (ascii field)
open Options.Record (string)
open ResultTable (Names Payload result own)
open GeneratorMeta (V num str)
open PrototypeTaint (Default)

inductive Probe where
  | locale | kind | form | currency | currencyDisplay | integer | min | max | low | high
  deriving Repr, Lean.ToExpr, DecidableEq

def Probe.name : Probe → String
  | .locale => "locale"
  | .kind => "type"
  | .form => "notation"
  | .currency => "currency"
  | .currencyDisplay => "currencyDisplay"
  | .integer => "minimumIntegerDigits"
  | .min => "minimumFractionDigits"
  | .max => "maximumFractionDigits"
  | .low => "minimumSignificantDigits"
  | .high => "maximumSignificantDigits"

def Probe.expects (s : Text) : Probe → Option V
  | .locale => some (string s)
  | .kind => some (str "cardinal")
  | .form => some (str "standard")
  | .integer => some (num 1)
  | .min => some (num 0)
  | .max => some (num 3)
  | _ => none

def order : List Probe :=
  [.locale,.kind,.form,.currency,.currencyDisplay,.integer,.min,.max,.low,.high]

def requests (s : Text) (xs : List Probe) : Requests :=
  xs.map fun key => (ascii key.name,key.expects s)

def names := PluralOrder.Cell.keys .blank true

def defaultText (key fallback : String) : V :=
  let raw := Options.Record.read [] key
  if raw = .undef then str fallback else raw

def payload (s : Text) (rest : Payload) (k : Text) : V :=
  let digits := PluralOrder.Cell.parts .blank
  if k = ascii "locale" then string s
  else if k = ascii "type" then defaultText "type" "cardinal"
  else if k = ascii "notation" then defaultText "notation" "standard"
  else if k = ascii "minimumIntegerDigits" then num 1
  else if k = ascii "minimumFractionDigits" then num (digits.fraction.getD .decimal).low
  else if k = ascii "maximumFractionDigits" then num (digits.fraction.getD .decimal).high
  else rest k

def record (s : Text) (rest : Payload) := result (payload s rest) names

def member (x : Text) (ks : Names) := ks.any fun k => decide (k = x)

theorem member_iff {x : Text} {ks : Names} : member x ks = true ↔ x ∈ ks := by
  induction ks with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons k ks ih =>
    change (decide (k = x) || member x ks) = true ↔ _
    rw [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih]
    exact or_congr eq_comm Iff.rfl

theorem not_member {x : Text} {ks : Names} (miss : member x ks = false) : x ∉ ks :=
  fun hit => by cases miss.symm.trans (member_iff.mpr hit)

theorem shape (s : Text) (rest : Payload) (p : Probe) :
    (record s rest).own (field p.name) = (p.expects s).map Descriptor.fresh := by
  have here (k : Text) (mem : k ∈ names) :
      (record s rest).own (.string k) = some (.fresh (payload s rest k)) := own mem _
  have absent (k : Text) (miss : k ∉ names) :
      (record s rest).own (.string k) = none := PluralOrder.absent miss _
  cases p
  · exact here (ascii "locale") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "type") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "notation") (member_iff.mp (by kernel_rfl))
  · exact absent (ascii "currency") (not_member (by kernel_rfl))
  · exact absent (ascii "currencyDisplay") (not_member (by kernel_rfl))
  · exact here (ascii "minimumIntegerDigits") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "minimumFractionDigits") (member_iff.mp (by kernel_rfl))
  · exact here (ascii "maximumFractionDigits") (member_iff.mp (by kernel_rfl))
  · exact absent (ascii "minimumSignificantDigits") (not_member (by kernel_rfl))
  · exact absent (ascii "maximumSignificantDigits") (not_member (by kernel_rfl))

theorem probeLocale {s : Text} (ordinary : Default s) :
    IntlProbeRecord.ProbeOK (string s) DataProbe.trial := by
  have ne : string s ≠ str "unlikelyValue" := by
    intro eq
    have text : s = ascii "unlikelyValue" := Datum.text.inj (Objects.Value.primitive.inj eq)
    have short := ordinary.shape
    rw [text] at short
    cases short
  refine ⟨?_,ne⟩
  change (if string s = str "unlikelyValue" then some (str "unlikelyValue2") else some DataProbe.trial) = _
  exact ite_eq_right ne

theorem eligible {s : Text} (ordinary : Default s) (p : Probe) {v} (valid : p.expects s = some v) :
    ∃ dummy, IntlProbeRecord.ProbeOK v dummy := by
  cases p <;> cases valid
  · exact ⟨_,probeLocale ordinary⟩
  · exact ⟨DataProbe.trial,rfl,by decide⟩
  · exact ⟨DataProbe.trial,rfl,by decide⟩
  · exact ⟨num 0,rfl,by decide⟩
  · exact ⟨num 1,rfl,by decide⟩
  · exact ⟨num 2,rfl,by decide⟩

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

end JsProof.Test262.IntlPluralProperties
