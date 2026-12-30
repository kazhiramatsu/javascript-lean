import ObjectIntlCatalogKeyword
import ObjectIntlCatalogEra
import ObjectIntlCanonicalTag

/-!
ECMA-402 (2026) §§15.1.1 and 15.1.3 for one Unicode keyword.
Language tags are restricted to unaliased base names. CLDR 48 BCP47
data maps the two well-formed calendar aliases. Values need not be
supported by Collator, DateTimeFormat or NumberFormat.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Keyword
open Values (Text)
open Options (ascii)
open Catalogue (keyword render)
open LocaleOptions (inType)
open Language (parts)

inductive Field where
  | calendar | collation | numbering
  deriving DecidableEq, Repr, Lean.ToExpr

def Field.kind : Field → LocaleOptions.Kind
  | .calendar => .calendar
  | .collation => .collation
  | .numbering => .numbering

def Field.name (k : Field) := k.kind.name

def Field.key : Field → String
  | .calendar => "ca"
  | .collation => "co"
  | .numbering => "nu"

def Field.method : Field → String
  | .calendar => "getCalendars"
  | .collation => "getCollations"
  | .numbering => "getNumberingSystems"

def Field.alias (k : Field) (s : Text) :=
  match k with
  | .calendar => some (Catalogue.Era.canon s)
  | _ => none

def canonical (k : Field) (s : Text) :=
  let v := (k.alias (keyword s)).getD (keyword s)
  if v = ascii "true" then [] else v

theorem renders {k : Field} {s} (ok : inType s = true) :
    render k.alias s = some (canonical k s) := by
  have valid : Catalogue.recognized s = true := ok
  rw [render,valid]
  rfl

theorem valid_option (k : Field) {s} (ok : inType s = true) : k.kind.Valid s := by
  cases k <;> exact ok

def prefixTag (base : Text) (k : Field) := base ++ ascii "-u-" ++ ascii k.key
def tagged (base : Text) (k : Field) (s : Text) :=
  prefixTag base k ++ (if s = [] then [] else 45 :: s)

def merge : List Text → Text
  | [] => []
  | x::xs => x ++ Canonical.suffix xs

def bases := ["de","en","und","zh"].map ascii

def extension (k : Field) : List Text → Option (Option Text)
  | [] => some none
  | u::key::tail =>
    if u = ascii "u" ∧ key = ascii k.key ∧ tail.all LocaleOptions.typePart = true then
      some (some (canonical k (merge tail)))
    else none
  | _ => none

inductive Extension (k : Field) : List Text → Option Text → Prop where
  | none : Extension k [] none
  | some {tail : List Text} : (∀ x ∈ tail, LocaleOptions.typePart x = true) →
      Extension k (ascii "u" :: ascii k.key :: tail) (some (canonical k (merge tail)))

theorem extension_ok {k : Field} {words old} (ok : extension k words = some old) :
    Extension k words old := by
  cases words with
  | nil => cases ok; exact .none
  | cons u tail =>
    cases tail with
    | nil => cases ok
    | cons name rest =>
      rw [extension] at ok
      split at ok
      next good =>
        obtain ⟨rfl,rfl,all⟩ := good
        cases ok
        exact .some ((Values.checked_all ..).mp all)
      next => cases ok

structure Entry where
  base : Text
  value : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Entry.tag (k : Field) (e : Entry) := tagged e.base k e.value

def applyOption (k : Field) (pre : Option Text) : Option Text → Option Text
  | none => pre
  | some v => if Strings.allowed v && inType v then some (canonical k v) else none

def permitted (raw : Text) :=
  Strings.allowed raw && !Language.rejected raw && Canonical.admitted (parts raw).1 bases

def make (k : Field) (raw : Text) (opt : Option Text) : Option Entry := do
  guard (permitted raw)
  let pre ← extension k (parts raw).2
  let chosen ← applyOption k pre opt
  return ⟨(parts raw).1,chosen⟩

theorem overridden {k raw x y} (good : permitted raw = true)
    (parsed : extension k (parts raw).2 = some x)
    (ok : Strings.allowed y && inType y) :
    make k raw (some y) = some ⟨(parts raw).1,canonical k y⟩ := by
  rw [make,good,parsed]
  dsimp only [guard,Bind.bind,Option.bind]
  rw [applyOption,ok]
  rfl

end JsProof.Objects.Intl.Keyword
