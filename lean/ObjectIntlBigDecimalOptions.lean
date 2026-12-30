import ObjectIntlFormatRealm
import ObjectIntlRoundSetup
import ObjectIntlGroupingRender

/-!
ECMA-402 §16.1.1. The default fraction slots for percent differ
from decimal. Maximum-significant-digits takes precedence under auto.
The literal options contain only data properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.BigDecimal
open Values (Text)
open Options (ascii)
open Digits.Access (Entries literal peek)
set_option exponentiation.threshold 4096

inductive Plan where
  | standard | significant (percent : Bool) | zeros
  deriving Repr, Lean.ToExpr, DecidableEq

def Plan.percent : Plan → Bool
  | .significant p => p
  | _ => false

def Plan.fields : Plan → Entries
  | .standard => []
  | .significant p => [("maximumSignificantDigits",Format.natural 4)] ++
      if p then [("style",Format.primitive "percent")] else []
  | .zeros => [("minimumFractionDigits",Format.natural 3)]

def Plan.input : Plan → Digits.Input
  | .standard => {}
  | .significant _ => {last:=some (.ofNat 4)}
  | .zeros => {low:=some (.ofNat 3)}

def Plan.bag (p : Plan) : Object := if p = .standard then {} else literal p.fields
def Plan.defaultLimits (p : Plan) : Digits.Limits := if p.percent then ⟨0,0⟩ else .decimal

def Plan.slots : Plan → Digits.Parts
  | .standard => ⟨some ⟨0,3⟩,none,1,.auto⟩
  | .significant _ => ⟨none,some ⟨1,4⟩,1,.auto⟩
  | .zeros => ⟨some ⟨3,3⟩,none,1,.auto⟩

structure Setup (p : Plan) : Prop where
  read : Digits.Access.Read p.bag p.input
  digits : Digits.Evaluated p.input p.defaultLimits (.ok p.slots)
  style : peek p.bag "style" = (if p.percent then Format.primitive "percent" else .undef)
  direction : Round.mode (peek p.bag "roundingMode") = some .halfExpand
  width : Round.width (peek p.bag "minimumIntegerDigits") = some 1
  strip : Round.display (peek p.bag "trailingZeroDisplay") = some false
  grouping : Round.grouping (peek p.bag "useGrouping") = some false

theorem setup (p : Plan) : Setup p := by
  match p with
  | .standard | .significant true | .significant false | .zeros =>
      exact ⟨Digits.Access.interpreted rfl,Digits.evaluated rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Site where
  | us | germany
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.region : Site → Grouping.Place
  | .us => .american
  | .germany => .german
def Site.tag (site : Site) := ascii site.region.code
def Site.keys : Site → Sign.Site
  | .us => .en
  | .germany => .de

theorem locale (l : Site) :
    Language.Necessary l.tag ∧ Canonical.normalized l.tag = l.tag ∧
    Sign.locale l.tag = some l.keys ∧ l.region.secondary = 3 := by
  cases l <;> exact ⟨Canonical.envelope rfl,rfl,rfl,rfl⟩

end JsProof.Objects.Intl.BigDecimal
