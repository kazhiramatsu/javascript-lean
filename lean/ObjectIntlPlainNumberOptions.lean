import ObjectIntlBigDecimal
import ObjectIntlFormatWorld

/-!
The three positive NumberFormat constructors. Omitted options have a null
prototype, explicit literals use an ordinary prototype. The current English
data contract keeps grouping and decimal settings distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PlainNumber
open Values (Text)
open Digits.Access (literal peek)
set_option exponentiation.threshold 4096

inductive Plan where
  | usual | percent | precise
  deriving Repr, Lean.ToExpr, DecidableEq

def Plan.options : Plan → Digits.Access.Entries
  | .usual => []
  | .percent => [("style",Format.primitive "percent")]
  | .precise => [("maximumFractionDigits",Format.natural 20)]

def Plan.bag (p : Plan) := if p = .usual then ({} : Object) else literal p.options
def Plan.base (p : Plan) : Digits.Limits := if p = .percent then ⟨0,0⟩ else .decimal
def Plan.digits (p : Plan) : Digits.Input :=
  if p = .precise then {high:=some (.ofNat 20)} else {}

def Plan.slots : Plan → Digits.Parts
  | .usual => ⟨some ⟨0,3⟩,none,1,.auto⟩
  | .percent => ⟨some ⟨0,0⟩,none,1,.auto⟩
  | .precise => ⟨some ⟨0,20⟩,none,1,.auto⟩

def Plan.locale (p : Plan) : Option Text :=
  if p = .precise then some BigDecimal.Site.us.tag else none

structure Setup (p : Plan) : Prop where
  request : ∀ t, p.locale = some t → Language.Necessary t ∧ Canonical.normalized t = t
  input : Digits.Access.Read p.bag p.digits
  accepted : Digits.Evaluated p.digits p.base (.ok p.slots)
  style : peek p.bag "style" = (if p = .percent then Format.primitive "percent" else .undef)
  sign : peek p.bag "signDisplay" = .undef
  direction : Round.mode (peek p.bag "roundingMode") = some .halfExpand
  width : Round.width (peek p.bag "minimumIntegerDigits") = some 1
  strip : Round.display (peek p.bag "trailingZeroDisplay") = some false
  grouping : Round.grouping (peek p.bag "useGrouping") = some false

theorem setup (p : Plan) : Setup p := by
  have valid : ∀ t, p.locale = some t → Language.Necessary t ∧ Canonical.normalized t = t := by
    intro t ok
    rw [Plan.locale] at ok
    split at ok
    · cases ok;exact ⟨(BigDecimal.locale .us).1,(BigDecimal.locale .us).2.1⟩
    · cases ok
  cases p <;> exact ⟨valid,Digits.Access.interpreted rfl,Digits.evaluated rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem options {p : Plan} {h : Bound.State} (call : Calls Bound.Data) {i : ObjectId}
    (root : h.node 0 = some {}) (bag : h.node i = some p.bag) :
    Digits.Access.Walk call h i p.bag (Options.names .number) := by
  rw [Plan.bag] at bag ⊢
  split at bag
  next eq => rw [ite_eq_left eq];exact Format.empty call bag _
  next ne => rw [ite_eq_right ne];exact Digits.Access.walk call root bag (Digits.Access.plain _) _

end JsProof.Objects.Intl.PlainNumber
