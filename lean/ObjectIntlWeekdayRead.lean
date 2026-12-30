import ObjectIntlWeekday
import ObjectIntlRecord
import ObjectIntlLocaleOperand

/-!
ECMA-402 §15.1.1. The option object is a plain literal
with exactly one own data property. String conversion and the upper
case replay both see the original value. This excludes user hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Weekday
open Values (Text Datum)
open Options (ascii field)
open Options.Record (initial fetched)
open LocaleOptions (ops Kind)

def options (d : Datum) : Options.Record.Bag := [("firstDayOfWeek",.primitive d)]

structure OptionRead (c : Strings.Codec) (d : Datum) (s : Text) : Prop where
  present : d ≠ .undef
  property : ∀ call, Get call (initial (options d)) 1 (field "firstDayOfWeek") (.object 1)
    2 (.normal (.primitive d),initial (options d))
  others : ∀ k call, field k ≠ field "firstDayOfWeek" →
    Get call (initial (options d)) 1 (field k) (.object 1)
      2 (.normal .undef,initial (options d))
  string : ∀ h, Strings.Coerced (ops c) h (.primitive d) .string c.asText (.normal s,h)
  representable : Text.Representable s

theorem option_read {c : Strings.Codec} {d : Datum} {s : Text}
    (some : d ≠ .undef) (got : c.asText (.primitive d) = .some (.normal s)) :
    OptionRead c d s := by
  refine ⟨some,fun call => fetched (options d) _ call,?_,fun h => .value rfl got,?_⟩
  · intro k call other
    have found := fetched (options d) k call
    rw [Options.Record.read,options,Options.Record.lookup,ite_eq_right other] at found
    exact found
  · rw [Strings.Codec.asText] at got
    cases printed : c.render d with
    | none => rw [printed] at got; cases got
    | some t =>
      rw [printed] at got
      dsimp only [Bind.bind,Option.bind] at got
      split at got
      next ok => cases got; exact Strings.allowed_iff.mp ok
      next => cases got

structure Installed (s t : Text) : Prop where
  grammar : Kind.weekday.Valid s
  base : merge (ascii "en") (some s) = some t
  qualified : merge (ascii "en-u-fw-WED") (some s) = some t

theorem installed {s t} (ok : fromOption s = some t) : Installed s t :=
  ⟨(admitted ok).1,(replaces s).2.trans ok,(replaces s).1.trans ok⟩

end JsProof.Objects.Intl.Weekday
