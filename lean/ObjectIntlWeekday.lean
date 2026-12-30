import ObjectIntlInfoRecords
import ObjectIntlLocaleKind
import ObjectIntlCanonicalTag

/-!
ECMA-402 (2026) §§15.1.1, 15.5.15–17, Table 26.
In the supported en and en-u-fw-… tags the sole key is fw.
Identifiers without a recognized weekday can be valid locale options.
UTS #35 fw has no type aliases, and the special type true is elided.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Weekday
open Values (Text)
open Info (Day Week)
open Options (ascii)
open Language (lower)

def identifier : Day → Text
  | .mon => ascii "mon"
  | .tue => ascii "tue"
  | .wed => ascii "wed"
  | .thu => ascii "thu"
  | .fri => ascii "fri"
  | .sat => ascii "sat"
  | .sun => ascii "sun"

def day (s : Text) : Option Day :=
  ([.mon,.tue,.wed,.thu,.fri,.sat,.sun] : List Day).find? (fun d => decide (identifier d = s))

def choose (w : Week) (s : Text) : Week :=
  match day s with
  | some a => {w with firstDay:=a}
  | none => w

theorem inverse (d : Day) : day (identifier d) = some d := by cases d <;> rfl

theorem override {s : Text} {d : Day} (ok : day s = some d) (w : Week) :
    (choose w s).firstDay = d ∧ (choose w s).weekend = w.weekend := by
  rw [choose,ok]; exact ⟨rfl,rfl⟩

theorem fallback {s : Text} (missing : day s = none) (w : Week) : choose w s = w := by
  rw [choose,missing]

def canonical (s : Text) :=
  let value := s.map lower
  if value = ascii "true" then [] else value

def stringify (s : Text) :=
  ascii "en-u-fw" ++ if s.isEmpty then [] else 45::s

def parseId (s : Text) : Option Text :=
  match s.map lower with
  | [101,110,45,117,45,102,119] => some []
  | 101::110::45::117::45::102::119::45::v =>
    if LocaleOptions.inType v then some (canonical v) else none
  | _ => none

def fromOption (s : Text) : Option Text :=
  if LocaleOptions.Kind.weekday.admits s then some (canonical (LocaleOptions.weekday s))
  else none

def merge (tag : Text) (opt : Option Text) : Option Text := do
  if tag = ascii "en" then
    let some s := opt | none
    return ← fromOption s
  else
    let base ← parseId tag
    match opt with
    | some s => fromOption s
    | none => return base

theorem replaces (s : Text) :
    merge (ascii "en-u-fw-WED") (some s) = fromOption s ∧
    merge (ascii "en") (some s) = fromOption s := by
  exact ⟨rfl,rfl⟩

theorem admitted {s t} (ok : fromOption s = some t) :
    LocaleOptions.Kind.weekday.Valid s ∧ canonical (LocaleOptions.weekday s) = t := by
  unfold fromOption at ok
  split at ok
  next yes => exact ⟨yes,Option.some.inj ok⟩
  next => cases ok

end JsProof.Objects.Intl.Weekday
