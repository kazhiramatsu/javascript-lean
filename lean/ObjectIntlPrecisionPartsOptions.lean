import ObjectIntlPlainNumberLayout

/-!
ECMA-402 §16.1.1, SetNumberFormatUnitOptions and SetNumberFormatDigitOptions.
style=percent uses zero default fraction digits. A unit named percent
leaves the decimal defaults in place. Both explicit significant-digit
plans override those defaults.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PrecisionParts
open Options (ascii)
open Digits.Access (Entries literal peek)
set_option exponentiation.threshold 4096

inductive Plan where
  | percent | unit | three | fixed | one
  deriving Lean.ToExpr, Repr, DecidableEq

def Plan.fields : Plan → Entries
  | .percent => [("style",Format.primitive "percent")]
  | .unit => [("style",Format.primitive "unit"),("unit",Format.primitive "percent")]
  | .three => [("maximumSignificantDigits",Format.natural 3)]
  | .fixed => [("minimumSignificantDigits",Format.natural 3),
      ("maximumSignificantDigits",Format.natural 3)]
  | .one => [("maximumSignificantDigits",Format.natural 1)]

def Plan.input : Plan → Digits.Input
  | .percent | .unit => {}
  | .three => {last:=some (.ofNat 3)}
  | .fixed => {first:=some (.ofNat 3),last:=some (.ofNat 3)}
  | .one => {last:=some (.ofNat 1)}

def Plan.bag (p : Plan) := literal p.fields
def Plan.base (p : Plan) : Digits.Limits := if p = .percent then ⟨0,0⟩ else .decimal
def Plan.slots : Plan → Digits.Parts
  | .percent => PlainNumber.Plan.percent.slots
  | .unit => PlainNumber.Plan.usual.slots
  | .three => ⟨none,some ⟨1,3⟩,1,.auto⟩
  | .fixed => ⟨none,some ⟨3,3⟩,1,.auto⟩
  | .one => ⟨none,some ⟨1,1⟩,1,.auto⟩

def Plan.style : Plan → Value
  | .percent => Format.primitive "percent"
  | .unit => Format.primitive "unit"
  | _ => .undef

structure Setup (p : Plan) : Prop where
  request : Language.Necessary (ascii "en-US")
  normalized : Canonical.normalized (ascii "en-US") = ascii "en-US"
  read : Digits.Access.Read p.bag p.input
  digits : Digits.Evaluated p.input p.base (.ok p.slots)
  style : peek p.bag "style" = p.style
  unit : peek p.bag "unit" = (if p = .unit then Format.primitive "percent" else .undef)
  short : peek p.bag "unitDisplay" = .undef
  sign : peek p.bag "signDisplay" = .undef
  direction : Round.mode (peek p.bag "roundingMode") = some .halfExpand
  width : Round.width (peek p.bag "minimumIntegerDigits") = some 1
  strip : Round.display (peek p.bag "trailingZeroDisplay") = some false
  grouping : Round.grouping (peek p.bag "useGrouping") = some false
  walk : ∀ {h : Bound.State} (call : Calls Bound.Data) {i : ObjectId}, h.node 0 = some {} →
    h.node i = some p.bag → Digits.Access.Walk call h i p.bag (Options.names .number)

theorem setup (p : Plan) : Setup p := by
  have walk : ∀ {h : Bound.State} (call : Calls Bound.Data) {i : ObjectId}, h.node 0 = some {} →
    h.node i = some p.bag → Digits.Access.Walk call h i p.bag (Options.names .number) :=
    fun {_} call {_} base node => Digits.Access.walk call base node (Digits.Access.plain _) _
  cases p <;>
    exact ⟨(BigDecimal.locale .us).1,(BigDecimal.locale .us).2.1,Digits.Access.interpreted rfl,
      Digits.evaluated rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,walk⟩

end JsProof.Objects.Intl.PrecisionParts
