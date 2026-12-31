import Test262IntlHourCycleHelpers
import ObjectIntlHourCycleStyle
import ObjectIntlCollatorRequested

/-!
Source-specific calls use four independent data choices for
the German and English probes and for each French precedence probe.
The French assertions test membership in the two short cycles. They
do not require the current implementation's exact cycle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlHourCycle
open Values (Text Number)
open Objects


open Intl.HourCycle
open Intl.Options (ascii field)

def showWhen (f : Form) (c : Code) := if f.hour then some c else none

structure Registers (base : Text) (d : Data) (q : Request) (f : Form)
    (want : Option Code) : Prop where
  reads : Shown d q f want
  result : Inspected (locale base q) want

theorem registers {base d q f want}
    (eq : visible d q f.hour = want) : Registers base d q f want :=
  ⟨shown eq,inspected _ _⟩

def de := ascii "de"
def us := ascii "en-US"
def fr := ascii "fr"

structure Loop (f : Form) : Prop where
  values : ∀ x ∈ codes,
    shortCodes.any (fun y => Objects.ArraySearch.equal .includes (Intl.Locales.text y.id)
      (Intl.Locales.text x.id)) = x.short
  ext : ∀ x ∈ codes, ∀ d, Registers de d {extension:=some x} f (showWhen f x)
  option : ∀ x ∈ codes, ∀ d, Registers us d {clock:=some x} f (showWhen f x)
  overriding : ∀ d, Registers us d ⟨some .h12,some .h23,none⟩ f (showWhen f .h23)
  clock : ∀ d, Registers fr d ⟨none,some .h23,some true⟩ f (showWhen f d.twelve) ∧
    d.twelve ∈ shortCodes ∧ d.twelve.short = true
  extension : ∀ d, Registers fr d ⟨some .h24,none,some true⟩ f (showWhen f d.twelve) ∧
    d.twelve ∈ shortCodes ∧ d.twelve.short = true

theorem loop (f : Form) : Loop f := by
  refine ⟨fun x _ => (accepted x).2.2,?_,?_,?_,?_,?_⟩
  · intro x _ d; exact registers rfl
  · intro x _ d; exact registers rfl
  · intro d; exact registers rfl
  · intro d; exact ⟨registers rfl,(family d).1,d.early⟩
  · intro d; exact ⟨registers rfl,(family d).1,d.early⟩

structure Styled (time : Bool) : Prop where
  styles : ∀ w ∈ widths,
    Intl.DateStyle.Checked (fieldOf time) ⟨.text w.label,some (.string w.label)⟩
  each : ∀ w ∈ widths, Loop (.style time w)

theorem style (time : Bool) : Styled time := ⟨fun w _ => direct time w,fun _ _ => loop _⟩

def WithHour := Loop .numeric ∧ ∀ d,
  Registers fr d ⟨none,some .h12,some false⟩ .missing none

theorem withHour : WithHour := ⟨loop _,fun _ => registers rfl⟩

def UsesData :=
  (∀ x d, Matches x d ↔ Agrees d ∧ d.twelve = target x) ∧
  (∀ x ∈ names, Matches x (alternate x)) ∧ Rejected sample names 23 ∧
  (∀ b d opt, Registers b d ⟨none,none,opt⟩ .numeric (some (cycle d ⟨none,none,opt⟩)))

theorem uses : UsesData := ⟨exactCondition,fun _ _ => other _,firstFailure,fun _ _ _ => registers rfl⟩

end JsProof.Test262.IntlHourCycle
