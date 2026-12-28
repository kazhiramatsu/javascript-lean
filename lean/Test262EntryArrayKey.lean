import Test262EntryArrayNext

/-! ToPropertyKey requests the string hint. The admitted input forms
produce strings or symbols, plus undefined from a missing first slot.
Other results are outside this script language. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open Objects
open Assignments (ascii)

def conversion (init : Init) : Conversion.Operations State where
  get h i k := get (invoke init) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object fn => callable h fn
    | _ => false
  call h fn receiver args := match fn with
    | .object f => some (invoke init f receiver args h)
    | _ => none

def keyOf (h : Store) : V → Outcome State Key
  | .symbol s => (.normal (.symbol s),h)
  | .primitive (.text name) => (.normal (.string name),h)
  | .primitive .undef => (.normal (.string (ascii "undefined")),h)
  | _ => (.typeError,stop h)

def propertyKey (init : Init) (h : Store) (v : V) : Outcome State Key :=
  match Conversion.Exotic.run (conversion init) conversionSymbol h (some .string) v with
  | some (.normal value,t) => keyOf t value
  | some (.typeError,t) => (.typeError,t)
  | some (.throwValue e,t) => (.throwValue e,t)
  | none => (.typeError,stop h)

theorem converted (did : Conversion.Exotic.Converts (conversion init) conversionSymbol h
    (some .string) v (.normal value,t)) :
    propertyKey init h v = keyOf t value := by
  rw [propertyKey,Conversion.Exotic.run_iff.mpr did]

theorem symbol_key (init : Init) (h : Store) (s : SymbolId) :
    propertyKey init h (.symbol s) = (.normal (.symbol s),h) := rfl

theorem hint_seen (name : String) (h : Store) (result : Values.Text) :
    invoke (.hint name (ascii "string") result) converter (.object landing)
      [Conversion.Exotic.argument (some .string)] h =
        (.normal (.primitive (.text result)),
          {h with extra := {h.extra with converted := h.extra.converted + 1}}) := rfl

def policy (init : Init) : FromEntries.Policy State :=
  ⟨⟨invoke init,callable⟩,root,iteratorSymbol,propertyKey init⟩

end JsProof.Test262.EntryArray
