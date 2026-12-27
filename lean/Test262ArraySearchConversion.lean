import Test262ArraySearchRealm
import Test262NumberText

/-! Numeric conversion on the closed data-only realm. Strings follow the
StringNumericLiteral grammar and round to binary64 before truncation.
A singleton array contributes its element through join. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchScripts
open Objects Values ArraySearch

def stringOffset (s : Text) : Option Offset :=
  (NumericText.toNumber s).map truncate

def scalarOffset : Datum → Option (Objects.Completion Offset)
  | .text s => (stringOffset s).map Objects.Completion.normal
  | .big _ => some .typeError
  | .flag true => some (.normal (.natural 1))
  | .number n => some (.normal (truncate n))
  | _ => some (.normal (.natural 0))

-- The number spelling is checked against the original input by render.
-- A signed zero loses its sign during both ToString and truncation.
private def singleton : V → Option (Objects.Completion Offset)
  | .primitive (.number n) => do
    let _ ← NumberText.render n
    return .normal (truncate n)
  | .primitive (.text s) => (stringOffset s).map Objects.Completion.normal
  | .primitive .undef | .primitive .null | .primitive (.flag _) => some (.normal (.natural 0))
  | .symbol _ => some .typeError
  | _ => none

def objectOffset (h : Realm) (i : ObjectId) : Option (Objects.Completion Offset) := do
  if let some (_,wrapped) := h.extra.wrappers.find? (fun p => p.1 == i) then
    return ← scalarOffset wrapped
  let o ← h.node i
  -- Every other non-array has an unmodified, nonnumeric string tag.
  if !ArrayScripts.isArray h i then return .normal (.natural 0)
  let (length,_) ← Arrays.lengthOf o
  match length with
  | 0 => return .normal (.natural 0)
  | 1 =>
    let (value,_) ← ArrayScripts.read h i (Assign.indexKey 0)
    singleton value
  | _ => none

def convert (h : Realm) : V → Option (Outcome State Offset)
  | .primitive datum => (scalarOffset datum).map (fun n => (n,h))
  | .object i => (objectOffset h i).map (fun n => (n,h))
  | .symbol _ => some (.typeError,h)

def ops : Ops State := ordinary ArrayScripts.noCalls box convert

theorem convert_number (h : Realm) (n : Number) :
    ops.convert h (.primitive (.number n)) = some (.normal (truncate n),h) := rfl

theorem rejects_numeric_types (h : Realm) (z : Int) (s : SymbolId) :
    ops.convert h (.primitive (.big z)) = some (.typeError,h) ∧
    ops.convert h (.symbol s) = some (.typeError,h) := ⟨rfl,rfl⟩

theorem pure_conversion {h t : Realm} {x : V} {result : Objects.Completion Offset}
    (ok : ops.convert h x = some (result,t)) : t = h := by
  change convert h x = _ at ok
  cases x with
  | symbol => cases ok; rfl
  | primitive | object =>
    rw [convert] at ok
    obtain ⟨_,_,eq⟩ := Assign.map_some ok
    cases eq
    rfl

end JsProof.Test262.SearchScripts
