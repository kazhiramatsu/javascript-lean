import Test262LiteralEval
import ObjectKeys
import NumberPrecision

/-! Restrict direct eval to one closed literal. The integer grammar
uses the decimal key recognizer, with a separately proved bound and
an exact binary64 denotation. The Script contains no semicolon or
other expression, binding, escape outside strings or legacy octal. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralEval
open Values (Datum Text Number)
open Objects (Key)

def decode (s : Text) : Option Datum :=
  match (Key.string s).arrayIndex with
  | some n => some (.number (.ofNat n))
  | none => (single s).map Datum.text

inductive Closed (s : Text) : Datum → Prop where
  | integer : (Key.string s).IsArrayIndex n →
      (Number.ofNat n).finiteUnits = some (false,n*2^1074) → Closed s (.number (.ofNat n))
  | quoted : Literal s value → Closed s (.text value)

theorem decoded (hit : decode s = some d) : Closed s d := by
  unfold decode at hit
  split at hit
  next n eq =>
    cases hit
    have parsed := (Key.arrayIndex_iff _ _).mp eq
    exact .integer parsed (Number.natural_exact
      (Nat.le_trans (Nat.le_of_lt parsed.1) (by decide)))
  next =>
    cases eq : single s with
    | none => rw [eq] at hit;cases hit
    | some value =>
      rw [eq] at hit
      cases hit
      exact .quoted (literal eq)

def permitted (allow : Text → Bool) (s : Text) : Option Datum :=
  if allow s then decode s else none

theorem policy {allow : Text → Bool} :
    permitted allow s = some d ↔ allow s = true ∧ decode s = some d := by
  unfold permitted
  split
  next yes => exact ⟨fun hit => ⟨yes,hit⟩,fun ok => ok.2⟩
  next no =>
    constructor
    · intro hit;cases hit
    · intro ok;exact False.elim (no ok.1)

end JsProof.Test262.LiteralEval
