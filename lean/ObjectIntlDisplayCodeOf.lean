import ObjectIntlDisplayCodeSyntax
import ObjectIntlRecordRead
import ObjectIntlLanguageEntry

/-!
ECMA-402 §12.3.3. A branded receiver and string code suffice to isolate validation from locale data. Quantify over all language canonicalizers and string-valued translation tables. The constructor projection fixes fallback to code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayCode
open Values (Text)
open Options (ascii)
open Options.Record (Bag Results collect Initialized initialized)
open Locales (text)
abbrev Store := Heap Unit

def bag (t : Category) : Bag := [("type",text (ascii t.name))]
def options (t : Category) : Results := [
  ("localeMatcher",ascii "best fit"),("style",ascii "long"),("type",ascii t.name),
  ("fallback",ascii "code"),("languageDisplay",ascii "dialect")]

theorem chosen (t : Category) : Initialized .display (bag t) (options t) := by
  apply Options.Record.initialized
  cases t <;> rfl

structure Data where
  language : Text → Text
  fields : Text → Option Text

def canonical (data : Data) : Category → Text → Text
  | .calendar,s => s.map Language.lower
  | .dateTimeField,s => s
  | .region,s => s.map Canonical.upper
  | .language,s => data.language s

def translate (data : Data) (code : Text) := (data.fields code).getD code

def render (data : Data) (t : Category) (s : Text) :=
  text (translate data (canonical data t s))

def invoke (slots : Intl.Slots) (receiver : Value) (t : Category) (data : Data)
    (proto : ObjectId) (s : Text) (h : Store) : Option (Outcome Unit Value) := do
  if !Intl.initialized slots Service.display.name receiver then return (.typeError,h)
  let .normal raw ← Options.Range.codec.asText (text s) | none
  return if wellFormed t raw then (.normal (render data t raw),h)
    else LocaleEntry.range proto h

theorem asText {s : Text} (ok : Strings.allowed s = true) :
    Options.Range.codec.asText (text s) = some (.normal s) := by
  change (if Strings.allowed s then some (Completion.normal s) else none) = _
  rw [ok]
  rfl

theorem primitive {s : Text} (ok : Strings.allowed s = true) (h : Store) :
    Strings.Coerced Options.Range.ops h (text s) .string Options.Range.codec.asText
      (.normal s,h) := Options.Range.direct (asText ok)

theorem called {s : Text} (ok : Strings.allowed s = true) {slots receiver} (brand : Intl.initialized slots Service.display.name receiver = true)
    (t : Category) (data : Data) (proto : ObjectId) (h : Store) :
    invoke slots receiver t data proto s h =
      some (if wellFormed t s then (.normal (render data t s),h) else LocaleEntry.range proto h) := by
  rw [invoke,brand,asText ok]
  rfl

theorem unbranded {slots receiver} (brand : Intl.initialized slots Service.display.name receiver = false)
    (t : Category) (data : Data) (proto : ObjectId) (s : Text) (h : Store) :
    invoke slots receiver t data proto s h = some (.typeError,h) := by
  rw [invoke,brand]
  rfl

def ReturnsText (t : Category) (s : Text) := ∀ slots receiver,
  Intl.initialized slots Service.display.name receiver = true → ∀ data proto h,
  ∃ value, invoke slots receiver t data proto s h = some (.normal (text value),h) ∧
    (data.fields (canonical data t s) = some value ∨
      (data.fields (canonical data t s) = none ∧ value = canonical data t s))

def RaisesRange (t : Category) (s : Text) := ∀ slots receiver,
  Intl.initialized slots Service.display.name receiver = true → ∀ data proto (h : Store),
  let out := (h.allocate {prototype:=some proto}).2
  invoke slots receiver t data proto s h = some (.throwValue (.object h.nodes.length),out) ∧
    h.node h.nodes.length = none ∧ out.node h.nodes.length = some {prototype:=some proto}

theorem returned {s t} (valid : Strings.allowed s = true) (ok : Valid t s) : ReturnsText t s := by
  intro slots r brand data proto h
  refine ⟨translate data (canonical data t s),?_,?_⟩
  · rw [called valid brand,wellFormed_iff.mpr ok]
    rfl
  · unfold translate
    cases d : data.fields (canonical data t s) with
    | some v => exact .inl rfl
    | none => exact .inr ⟨rfl,rfl⟩

theorem raised {s t} (valid : Strings.allowed s = true) (ok : ¬ Valid t s) : RaisesRange t s := by
  intro slots r brand data proto h
  refine ⟨?_,Heap.allocate_fresh h {prototype:=some proto},Heap.node_allocate ..⟩
  rw [called valid brand,malformed_iff.mpr ok]
  rfl

end JsProof.Objects.Intl.DisplayCode
