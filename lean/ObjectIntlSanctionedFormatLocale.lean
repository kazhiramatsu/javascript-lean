import ObjectIntlSanctionedFormatParts
import ObjectIntlSanctionedLoop
import ObjectIntlPrototypeTaintLanguage
import ObjectIdentityCompare

/-!
The witness for unit translation is independent of Number.prototype.toLocaleString. Locale tables are parameters, with a nonempty unit part on either side of the ungrouped integer. Empty affixes alone would not imply the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SanctionedFormat
open Values (Text)
open Options (ascii)
open NumberUnit (Legal Executed)
open Sanctioned (Configured Covered)
open Sign (Parts Style)

def decimal : Round.Decimal := ⟨false,123,0⟩
def spelling := ascii "123"
def slots := Style.plain.slots
def rounded := Sign.raw .plain decimal
def number := (rounded.layout 1 false).whole
def defaults : NumberUnit.Input := ⟨.omitted,none,none⟩

structure Numeric : Prop where
  parsed : Round.Exact spelling decimal
  initialized : Digits.Evaluated {} .decimal (.ok slots)
  exact : Round.Rounded .halfExpand decimal slots rounded
  strip : rounded.layout 1 false = ⟨spelling,[]⟩
  total : Strings.allowed (chars (plain number)) = true

theorem numeric : Numeric := by
  refine ⟨Round.parsed rfl,(Sign.initialized .plain .auto).digits,Round.rounded rfl,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

structure Data where
  tag : Text
  units : Text → Frame

def Affix (xs : Parts) := ∀ p ∈ xs, p.1 = ascii "literal" ∨ p.1 = ascii "unit"

structure Site (f : Frame) : Prop where
  pre : Affix f.before
  post : Affix f.after
  visible : Visible f.before ∨ Visible f.after
  valid : Strings.allowed (f.renders number) = true

structure Available (d : Data) : Prop where
  locale : PrototypeTaint.Default d.tag
  visit : ∀ s, Legal s → Site (d.units s)

structure Formatted (d : Data) (s : Text) : Prop where
  supplied : Configured s
  omitted : Executed defaults .ready
  numeric : Numeric
  visible : Site (d.units s)
  differs : (d.units s).renders number ≠ chars (plain number)

  result : Identity.same (Locales.text ((d.units s).renders number))
    (Locales.text (chars (plain number))) = false

theorem formatted {d} (available : Available d) {s} (ok : Legal s) : Formatted d s := by
  have data := available.visit s ok
  have diff := distinct data.visible number
  refine ⟨Sanctioned.configured ok,NumberUnit.executes rfl,numeric,data,diff,?_⟩
  exact Bool.eq_false_iff.mpr (fun same => diff <|
    Values.Datum.text.inj (Value.primitive.inj ((Identity.same_iff _ _).mp same)))

theorem all {d} (available : Available d) : Covered (Formatted d) :=
  Sanctioned.covered (fun _ ok => formatted available ok)

end JsProof.Objects.Intl.SanctionedFormat
