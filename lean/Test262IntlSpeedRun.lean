import Test262IntlSpeedRead
import Test262IntlSpeedSample
import Test262IntlSpeedParts
import ObjectIntlSpeedRealm
import ObjectIntlSpeedMeter

/-!
The row order must be exactly the six numeric inputs. Every row must
pass every width in Object.entries order. Text and parts use the same
computed pattern, with a separately proved traversal for the parts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeed
open Values Objects


open Intl.Speed
open Intl.Sign (Site Parts)
open Intl.TagOrder (Entries)
open IntlPlainNumber (FromLiteral)

def allWidths (p : Width → Bool) := p .short && p .narrow && p .long

theorem every {p} (ok : allWidths p = true) : ∀ w, p w = true := by
  obtain ⟨⟨a,b⟩,c⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  intro w
  cases w with
  | short => exact a
  | narrow => exact b
  | long => exact c

def plain (l : Site) : Bool := decide (l = .en ∨ l = .de ∨ l = .ko)
def complete {α} (rows : List (Row α)) := decide (rows.map Prod.fst = inputs)

def stringOK (l : Site) (r : Row Text) :=
  allWidths fun w => decide (rendered l .speed w r.1 {} = r.2.select w) &&
    Strings.allowed (r.2.select w)

def partsOK (l : Site) (r : Row Parts) :=
  allWidths fun w => decide (parts l .speed w r.1 {} = r.2.select w)

def verify : Style → Program → Bool
  | .string,.string l rs => plain l && complete rs && rs.all (stringOK l)
  | .parts,.parts l rs => plain l && complete rs && rs.all (partsOK l)
  | .meter,.meter xs => decide (xs = inputs)
  | _,_ => false

def Each (x : Sample) := FromLiteral (source x) x.decimal ∧ Rounded x

def Entry {α : Type} (r : Row α) :=
  Each r.1 ∧ ∀ f : α → Objects.Value, Entries (r.2.fields f)

def StringsPass (l : Site) (rs : List (Row Text)) :=
  plain l = true ∧ rs.map Prod.fst = inputs ∧
  ∀ r ∈ rs, Entry r ∧ ∀ w, Created l .speed w ∧
    rendered l .speed w r.1 {} = r.2.select w ∧ Text.Representable (r.2.select w)

def PartsPass (l : Site) (rs : List (Row Parts)) :=
  plain l = true ∧ rs.map Prod.fst = inputs ∧
  ∀ r ∈ rs, Entry r ∧ ∀ w, Created l .speed w ∧
    parts l .speed w r.1 {} = r.2.select w ∧ Observed (r.2.select w)

def MetersPass (xs : List Sample) :=
  xs = inputs ∧ ∀ w, Created .en .meter w ∧ ∀ x ∈ xs, Each x ∧
    Observed (parts .en .meter w x {}) ∧
    Meter (parts .en .meter w x {}) (rendered .en .meter w x {})

def Passed : Style → Program → Prop
  | .string,.string l rs => StringsPass l rs
  | .parts,.parts l rs => PartsPass l rs
  | .meter,.meter xs => MetersPass xs
  | _,_ => False

theorem verified {style p} (ok : verify style p = true) : Passed style p := by
  cases style <;> cases p <;> try contradiction
  case string.string l rs =>
    obtain ⟨⟨site,full⟩,yes⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨site,of_decide_eq_true full,?_⟩
    intro r mem
    refine ⟨⟨input _,r.2.entries⟩,?_⟩
    intro w
    obtain ⟨spelled,valid⟩ := Bool.and_eq_true_iff.mp
      (every ((checked_all _ rs).mp yes r mem) w)
    exact ⟨created _ _ _,of_decide_eq_true spelled,Strings.allowed_iff.mp valid⟩
  case parts.parts l rs =>
    obtain ⟨⟨site,full⟩,yes⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨site,of_decide_eq_true full,?_⟩
    intro r mem
    refine ⟨⟨input _,r.2.entries⟩,?_⟩
    intro w
    have eq : parts l .speed w r.1 {} = r.2.select w :=
      of_decide_eq_true (every ((checked_all _ rs).mp yes r mem) w)
    exact ⟨created _ _ _,eq,eq ▸ observed l .speed w r.1 {}⟩
  case meter.meter xs =>
    exact ⟨of_decide_eq_true ok,fun w => ⟨created _ _ _,fun x _ =>
      ⟨input x,observed _ _ _ _ _,meter _ _⟩⟩⟩

end JsProof.Test262.IntlSpeed
