import ObjectIntlPlainNumberLayout
import ObjectIntlNumberUnitSyntax

/-!
ECMA-402 §§16.1.1, 16.5.1. Fixed USD and EUR minor units.
The integer currency plan explicitly sets maximumFractionDigits to zero.
An omitted minimumFractionDigits therefore falls to zero as well.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberSpan
open Options (ascii)
open Values (Text)
open Digits.Access (literal peek)
set_option exponentiation.threshold 4096

inductive Site where
  | us | portugal
  deriving Lean.ToExpr, Repr, DecidableEq

def Site.tag : Site → Text
  | .us => ascii "en-US"
  | .portugal => ascii "pt-PT"

def Site.currency : Site → String
  | .us => "USD"
  | .portugal => "EUR"

def Site.group : Site → Text
  | .us => [44]
  | .portugal => [160]

def Site.point : Site → Text
  | .us => [46]
  | .portugal => [44]

def Site.mode : Site → GroupDigits.Mode
  | .us => .auto
  | .portugal => .min2

inductive Plan where
  | whole | signed | decimal
  deriving Lean.ToExpr, Repr, DecidableEq

def Plan.fields (p : Plan) (l : Site) : Digits.Access.Entries :=
  if p = .decimal then [] else
    [("style",Format.primitive "currency"),("currency",Format.primitive l.currency)] ++
    if p = .whole then [("maximumFractionDigits",Format.natural 0)]
    else [("signDisplay",Format.primitive "always")]

def Plan.bag (p : Plan) (l : Site) : Object :=
  if p = .decimal then {} else literal (p.fields l)

def Plan.slots : Plan → Digits.Parts
  | .whole => ⟨some ⟨0,0⟩,none,1,.auto⟩
  | .signed => ⟨some ⟨2,2⟩,none,1,.auto⟩
  | .decimal => ⟨some ⟨0,3⟩,none,1,.auto⟩

def Plan.input (p : Plan) : Digits.Input :=
  if p = .whole then {high:=some (.ofNat 0)} else {}

def Plan.base (p : Plan) : Digits.Limits :=
  if p = .decimal then .decimal else ⟨2,2⟩

structure Setup (l : Site) (p : Plan) : Prop where
  request : Language.Necessary l.tag
  normalized : Canonical.normalized l.tag = l.tag
  code : NumberUnit.Currency (ascii l.currency)
  read : Digits.Access.Read (p.bag l) p.input
  digits : Digits.Evaluated p.input p.base (.ok p.slots)
  style : peek (p.bag l) "style" = (if p = .decimal then .undef else Format.primitive "currency")
  currency : peek (p.bag l) "currency" =
    (if p = .decimal then .undef else Format.primitive l.currency)
  sign : peek (p.bag l) "signDisplay" = (if p = .signed then Format.primitive "always" else .undef)
  direction : Round.mode (peek (p.bag l) "roundingMode") = some .halfExpand
  width : Round.width (peek (p.bag l) "minimumIntegerDigits") = some 1
  grouping : Round.grouping (peek (p.bag l) "useGrouping") = some false

theorem setup (l : Site) (p : Plan) : Setup l p := by
  cases l <;> cases p <;>
    exact ⟨Canonical.envelope rfl,rfl,NumberUnit.currency_iff.mp rfl,Digits.Access.interpreted rfl,
      Digits.evaluated rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem options {l p} {h : Bound.State} (call : Calls Bound.Data) {i : ObjectId}
    (root : h.node 0 = some {}) (bag : h.node i = some (Plan.bag p l)) :
    Digits.Access.Walk call h i (p.bag l) (Options.names .number) := by
  rw [Plan.bag] at bag ⊢
  split at bag
  next eq => rw [ite_eq_left eq];exact Format.empty call bag _
  next ne => rw [ite_eq_right ne];exact Digits.Access.walk call root bag (Digits.Access.plain _) _

end JsProof.Objects.Intl.NumberSpan
