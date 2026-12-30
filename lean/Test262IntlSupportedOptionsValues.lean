import ObjectIntlMatcherResult
import Test262IntlSupportedListsRows

/-!
The object row resolves @@toPrimitive before looking up toString. A
successful method call requires this to be the same literal, accepts
no arguments and returns the parsed text. The invalid rows consist
of primitives, which do not invoke user code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedOptions
open Values Objects


open Intl.Options.Choice (Input convertOps textValue)
open Intl.Options (validate)
open Intl.Matcher (present names fallback realm)
open Intl.ResolvedRequest (Resolution)
open IntlSupportedLists (printable Printed printed)
open IntlLocaleRange (codec)

def ops (v : Input) : Strings.Ops Unit :=
  ⟨codec,convertOps v,11,fun _ _ => none⟩

def positive (v : Input) :=
  match v.text with
  | none => true
  | some t => Strings.allowed t && decide (validate names t = Intl.Options.Decision.accepted t)

theorem rendered (v : Input) (d : Resolution) (t : Text) (read : v.text = some t)
    (safe : Strings.allowed t = true) :
    Strings.Coerced (ops v) (realm d v.value) v.value .string codec.asText
      (.normal t,realm d v.value) := by
  have convert : Conversion.Exotic.run (convertOps v) 11 (realm d v.value)
      (some .string) v.value = some (.normal (textValue t),realm d v.value) := by
    cases v with
    | missing => cases read
    | string x | method x => cases read; rfl
  refine .value (x:=textValue t) (Conversion.Exotic.run_iff.mp convert) ?_
  change (do let u ← some t; if Strings.allowed u then some (Completion.normal u) else none) = _
  dsimp only [Bind.bind,Option.bind]
  rw [safe]
  rfl

def Allowed (v : Input) :=
  (∀ d t, v.text = some t → Strings.Coerced (ops v) (realm d v.value) v.value .string
    codec.asText (.normal t,realm d v.value)) ∧
    ∀ d m, Intl.Matcher.Returned d m (ops v) v.value (v.text.getD fallback)

theorem allowed {v : Input} (ok : positive v = true) : Allowed v := by
  cases eq : v.text with
  | none =>
    cases v with
    | method | string => cases eq
    | missing =>
      refine ⟨fun _ _ h => (by cases h),fun d m => ?_⟩
      exact Intl.Matcher.returned m (Intl.Matcher.missing d _)
  | some t =>
    rw [positive,eq] at ok
    have valid : Strings.allowed t && decide (validate names t = Intl.Options.Decision.accepted t) := ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at valid
    have presentValue : v.value ≠ .undef := by
      cases v with
      | missing => cases eq
      | string | method => intro h; cases h
    refine ⟨?_,fun d m => ?_⟩
    · intro d s read
      rw [eq] at read
      cases read
      exact rendered v d t eq valid.1
    · have selected := present (d:=d) (ops:=ops v) presentValue (rendered v d t eq valid.1)
      rw [valid.2] at selected
      rw [eq]
      exact Intl.Matcher.returned m selected

def negative (v : Objects.Value) :=
  printable v && decide (v ≠ .undef) &&
    match codec.asText v with
    | some (.normal s) => decide (validate names s = .rangeError)
    | _ => false

def Denied (v : Objects.Value) :=
  Printed v ∧ ∃ t, codec.asText v = some (.normal t) ∧
    ∀ d, Intl.Matcher.Rejected d (ops .missing) v t

theorem denied : ∀ v, negative v = true → Denied v := by
  intro v ok
  rw [negative,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨printed ok.1.1,?_⟩
  have bad := ok.2
  split at bad
  · next t eq =>
      refine ⟨t,eq,fun d => Intl.Matcher.rejected ok.1.2 ?_ (of_decide_eq_true bad)⟩
      cases v with
      | object i | symbol i => cases eq
      | primitive p => exact .value (x:=.primitive p) (Conversion.Exotic.run_iff.mp rfl) eq
  · cases bad

end JsProof.Test262.IntlSupportedOptions
