import ObjectIntlPrototypeTaintAccess
import ObjectIntlPrototypeTaintLanguage
import ObjectIntlFilterInputs
import ObjectIntlIgnoredComparison

/-!
ECMA-402 §§9.2.1, 9.2.3–4 and 9.2.7. A non-default match must correspond to a requested locale. Best fit is otherwise left open. A valid fallback locale supplied by the host remains unchanged because there is no extension sequence to amend.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PrototypeTaint
open Values (Text)
open Options (field)
open Ignored (Owner)
open Locales (text)

def choice (explicit : Bool) : Filter.Choice := if explicit then .lookup else .absent

structure Matcher where
  select : Text → List Text → Option Text
  nonDefault : ∀ name requests locale, select name requests = some locale →
    ∃ item, item ∈ requests

def resolve (m : Matcher) (explicit : Bool) (fallback : Text) (requests : List Text) :=
  (m.select (choice explicit).name requests).getD fallback

theorem emptyResolution (m : Matcher) (explicit : Bool) (fallback : Text) :
    resolve m explicit fallback [] = fallback := by
  unfold resolve
  cases got : m.select (choice explicit).name [] with
  | none => rfl
  | some x =>
    obtain ⟨item,hit⟩ := m.nonDefault _ _ _ got
    cases hit

def localeKey := field "locale"

structure Exposed (s : Owner) (ks : List String) (explicit : Bool)
    (m : Matcher) (fallback : Text) : Prop where
  prepared : Ignored.Bound s
  locales : ∀ {S} (ops : Canonical.Ops S) (h : Heap S),
    Canonical.collectInput ops h .undef = some (.normal [],h)
  omitted : explicit = false → EmptyOptions.Clean s.service (child ks)
  argument : explicit = true → DefinedOwn ks matcher lookup
  reads : explicit = true → ∀ call, Read ks call (Options.keys s.service)
    ((Options.keys s.service).map value)
  result : (if explicit then value matcher else Value.undef) = (choice explicit).property
  selects : Filter.method (choice explicit).property = some (choice explicit).name
  resolved : resolve m explicit fallback [] = fallback
  projection : DefinedOwn ks localeKey (text (resolve m explicit fallback []))
  language : Default (resolve m explicit fallback [])

theorem exposed (s : Owner) (ks : List String) (explicit : Bool) (m : Matcher)
    {fallback : Text} (valid : accepted fallback = true) : Exposed s ks explicit m fallback := by
  have other : s.service ≠ .display := by cases s <;> intro h <;> cases h
  refine ⟨Ignored.bound s,fun _ _ => rfl,fun _ => EmptyOptions.clean other _,fun _ =>
    definedOwn ..,fun _ _ => readAll ..,by cases explicit <;> rfl,Filter.Choice.chosen _,emptyResolution ..,
    definedOwn ..,?_⟩
  rw [emptyResolution]
  exact recognized valid

end JsProof.Objects.Intl.PrototypeTaint
