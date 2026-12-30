import Test262IntlSupportedListsRead
import ObjectIntlFilterInputs
import ObjectIntlRows
import Test262IntlLocaleRangeNumbers

/-!
The localeMatcher choice is checked separately from the empty result.
The rejection-message expression is evaluated before assert.throws.
In particular a Symbol would throw too soon and is not accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedLists
open Values Objects


open Intl.Filter (Choice noArguments EmptyResult explicit)
open Intl.Locales (text Fails)
open Intl.Options (Each ascii every each)
open IntlLocaleRange (codec)

def label (v : Objects.Value) : Option Choice :=
  if v = text (ascii "lookup") then some .lookup
  else if v = text (ascii "best fit") then some .fit
  else none

def chosen (v : Objects.Value) := (label v).isSome
def Used (v : Objects.Value) :=
  ∃ c, label v = some c ∧ c ≠ .absent ∧ c.property = v ∧
    EmptyResult (explicit c) noArguments (.object 9) c

theorem used : ∀ v, chosen v = true → Used v := by
  intro v ok
  by_cases lookup : v = text (ascii "lookup")
  · cases lookup
    exact ⟨.lookup,rfl,by decide,rfl,Intl.Filter.empty _⟩
  by_cases fit : v = text (ascii "best fit")
  · cases fit
    exact ⟨.fit,rfl,by decide,rfl,Intl.Filter.empty _⟩
  rw [chosen,label,ite_eq_right lookup,ite_eq_right fit] at ok
  cases ok

def printable (v : Objects.Value) :=
  match codec.asText v with
  | some (.normal s) => decide (s.length ≤ 512)
  | _ => false

def Printed (v : Objects.Value) :=
  ∃ s, codec.asText v = some (.normal s) ∧ s.length ≤ 512 ∧ Text.Representable s

theorem printed {v} (ok : printable v = true) : Printed v := by
  rw [printable] at ok
  split at ok
  · next s eq => exact ⟨s,eq,of_decide_eq_true ok,Strings.rendered eq⟩
  · cases ok

def wrong (v : Objects.Value) := printable v && Intl.Locales.excluded v
def Wrong (v : Objects.Value) := Printed v ∧ Fails (.element v) .type

theorem denied : ∀ v, wrong v = true → Wrong v := by
  intro v ok
  rw [wrong,Bool.and_eq_true] at ok
  exact ⟨printed ok.1,.element (Intl.Locales.wrong ok.2)⟩

def verify : Program → Bool
  | .omitted | .boxes => true
  | .matchers xs => every (xs.map text) chosen
  | .elements xs => every xs wrong

def Observed : Program → Prop
  | .omitted => EmptyResult noArguments noArguments .undef .absent ∧
    EmptyResult noArguments noArguments (.object 9) .absent
  | .boxes => (∀ self opts m, Intl.Filter.call self (.primitive .null) opts noArguments m =
      some (.typeError,noArguments)) ∧
    EmptyResult noArguments noArguments (.object 9) .absent ∧
    Intl.Filter.Boxed (ArrayCallback.indexValue 5) 3 ∧ Intl.Filter.Boxed (.primitive (.flag true)) 1
  | .matchers xs => Each (xs.map text) chosen Used
  | .elements xs => Each xs wrong Wrong

theorem observed {p} (ok : verify p = true) : Observed p := by
  cases p with
  | omitted => exact And.intro Intl.Filter.missing (Intl.Filter.empty .absent)
  | boxes => exact And.intro Intl.Filter.nullValue (And.intro (Intl.Filter.empty .absent)
      (And.intro Intl.Filter.five Intl.Filter.truth))
  | matchers => exact each ok used
  | elements => exact each ok denied
end JsProof.Test262.IntlSupportedLists
