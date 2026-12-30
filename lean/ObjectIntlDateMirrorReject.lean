import ObjectIntlDateMirrorGate

/-!
Failures common to DateTimeFormat and valid Date receivers occur in the locale or option prefix, before any required/default choice is applied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateMirror
open NumericAbrupt (BadLocale Error)
open Options (ascii)
open Locales (text)

inductive Opt where
  | matcher | zone | hour | format
  deriving Repr, Lean.ToExpr, DecidableEq

def Opt.entry : Opt → String × Value
  | .matcher => ("localeMatcher",.primitive .null)
  | .zone => ("timeZone",text (ascii "invalid"))
  | .hour => ("hour",text (ascii "long"))
  | .format => ("formatMatcher",text (ascii "invalid"))

def Opt.bag (x : Opt) := Digits.Access.literal [x.entry]

inductive Issue where
  | locale (x : BadLocale)
  | options (o : Opt)
  deriving Repr, Lean.ToExpr, DecidableEq

def rows : List Opt := [.matcher,.zone,.hour,.format]
def issues := NumericAbrupt.localeRows.map Issue.locale ++ rows.map Issue.options

def Issue.error : Issue → Error
  | .locale x => (NumericAbrupt.Request.locale x).error
  | .options _ => .range

inductive Early (r : Registry) : Issue → Error → Prop where
  | locale {b : BadLocale} : Locales.Fails b.subject e.locale → Early r (.locale b) e
  | matcher : TestString.bag (.locale .date) .null = Opt.matcher.bag →
      TestString.Selected (.locale .date) .null .rangeError → Early r (.options .matcher) .range
  | zone {s} : bag "timeZone" s = Opt.zone.bag → Refused r s →
      Early r (.options .zone) .range
  | hour {s} : bag "hour" s = Opt.hour.bag → Selected "hour" s throughHour →
      (∀ c ∈ ["numeric","2-digit"], ascii c ≠ s) → Early r (.options .hour) .range
  | format : TestString.bag .formatMatcher (.text (ascii "invalid")) = Opt.format.bag →
      TestString.Selected .formatMatcher (.text (ascii "invalid")) .rangeError →
      Early r (.options .format) .range

theorem early {r : Registry} (missing : ¬r.has (ascii "invalid")) (p : Issue) : Early r p p.error := by
  cases p with
  | locale x => exact .locale (NumericAbrupt.failed x)
  | options o =>
    cases o with
    | matcher => exact .matcher rfl (TestString.selected (.locale .date) (x:=.null) rfl)
    | zone => exact .zone (s:=ascii "invalid") rfl (refused rfl rfl missing)
    | hour =>
      exact .hour (s:=ascii "long") rfl (selected rfl _ _
        ⟨["minute","second","fractionalSecondDigits","timeZoneName","formatMatcher","dateStyle","timeStyle"],rfl⟩)
        (Options.rejected rfl)
    | format => exact .format rfl (TestString.selected .formatMatcher (x:=.text (ascii "invalid")) rfl)

end JsProof.Objects.Intl.DateMirror
