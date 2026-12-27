import Test262ArraySearchRealm

/-! Numeric conversion on the closed data-only realm. Decimal strings
retain their fractional and exponent digits for the binary64 rounding
algorithm. Only unsigned hexadecimal strings and ASCII decimal strings
without whitespace are in this subgrammar. No fallback is used when
conversion of an operand cannot be justified. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchScripts
open Objects Values ArraySearch

private def digit10 (u : Nat) : Bool := decide (48 ≤ u ∧ u ≤ 57)

private def dropZeros : Text → Text
  | [] => []
  | 48 :: next :: tail =>
    if digit10 next then dropZeros (next :: tail) else 48 :: next :: tail
  | units => units

private def normalize : Text → Text
  | 45 :: rest => 45 :: dropZeros rest
  | 43 :: rest => 43 :: dropZeros rest
  | s => dropZeros s

private def decimalChar (u : Nat) : Bool :=
  digit10 u || [43,45,46,69,101].contains u

private def hexDigit (u : Nat) : Option Nat :=
  if digit10 u then some (u-48)
  else if 65 ≤ u ∧ u ≤ 70 then some (u-55)
  else if 97 ≤ u ∧ u ≤ 102 then some (u-87)
  else none

private def hex (n : Nat) : Text → Option Offset
  | [] => if n ≤ 2^53 then some (.natural n) else none
  | u :: rest => do hex (n*16 + (← hexDigit u)) rest

private def letter (u : Nat) : Bool := decide ((65 ≤ u ∧ u ≤ 90) ∨ (97 ≤ u ∧ u ≤ 122))

def stringOffset (s : Text) : Option Offset := do
  if s == Assignments.ascii "Infinity" || s == Assignments.ascii "+Infinity" then
    return .posInfinity
  if s == Assignments.ascii "-Infinity" then return .negInfinity
  if s.all letter then return .natural 0
  match s with
  | 48 :: 120 :: d :: rest | 48 :: 88 :: d :: rest => hex 0 (d :: rest)
  | _ => do
    guard (s.all decimalChar)
    let .ok tokens := Lex.lexAll (String.ofList ((normalize s).map Char.ofNat)) | none
    let (v,[]) ← Parser.scalar (tokens.map Lex.Token.kind) | none
    let .number n ← v.eval | none
    return truncate n

def scalarOffset : Datum → Option (Objects.Completion Offset)
  | .text s => (stringOffset s).map Objects.Completion.normal
  | .big _ => some .typeError
  | .flag true => some (.normal (.natural 1))
  | .number n => some (.normal (truncate n))
  | _ => some (.normal (.natural 0))

-- For [] or a singleton, only one primitive can contribute to join.
-- A numeric element is admitted here only when its decimal rendering
-- is that of a nonnegative exact small integer, including either zero.
private def singleton : V → Option (Objects.Completion Offset)
  | .primitive (.number n) => do return .normal (.natural (← naturalIndex n))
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
