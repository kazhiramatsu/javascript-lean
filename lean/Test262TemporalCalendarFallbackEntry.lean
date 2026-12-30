import Test262TemporalAliasString
import Test262TemporalInvalidRealm
import ObjectIntlCatalogEra

/-!
Calendar canonicalization uses AvailableCalendars before alias lookup.
A field string can use the bare identifier route, while an annotation
has already been parsed. Keep both host tables as explicit parameters
of the comparison. The deployed Intl table is a counterexample to a
host-independent assertion about this step.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarFallback
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

def acceptsCalendar : Family → Bool
  | .date | .dateTime | .monthDay | .yearMonth | .zonedDateTime => true
  | _ => false

structure Program where
  kind : Family
  name : Text
  fields : List (String × Literal)
  annotated : Text
  deriving Lean.ToExpr

def Program.site (p : Program) : TemporalInvalid.Site := ⟨p.kind,.fromString⟩

def unavailable (env : CalendarId.Host) (x : Text) := !env.has (x.map ISO.lowerASCII)

def draft := Objects.Intl.Catalogue.Era.draft.host
def deployed := Objects.Intl.Catalogue.Era.deployed.host

def distinguishes (x : Text) : Bool :=
  !CalendarId.plausible x && ISO.valueOK x && unavailable draft x && !unavailable deployed x

structure Rejected (env : CalendarId.Host) (x : Text) : Prop where
  argument : CalendarId.Source true x x
  noAlternate : ¬ CalendarId.Accepts env true x
  missing : env.has (x.map ISO.lowerASCII) = false

theorem rejects {env : CalendarId.Host} {x : Text} (ok : distinguishes x = true)
    (no : unavailable env x = true) : Rejected env x := by
  rw [distinguishes,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true'] at ok
  rw [unavailable,Bool.not_eq_true'] at no
  refine ⟨.bare rfl ok.1.1.2,?_,no⟩
  rintro ⟨y,src,hit⟩
  cases src with
  | bare => rw [no] at hit; cases hit
  | parsed pre _ => have h := pre.1; rw [ok.1.1.1] at h; cases h

theorem different {x : Text} (ok : distinguishes x = true) :
    unavailable draft x = true ∧ CalendarId.Accepts deployed true x := by
  rw [distinguishes,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',Bool.not_eq_true'] at ok
  have h := ok.2
  rw [unavailable,Bool.not_eq_false'] at h
  exact ⟨ok.1.2,_,.bare rfl ok.1.1.2,h⟩

end JsProof.Test262.TemporalCalendarFallback
