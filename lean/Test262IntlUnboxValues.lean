import ObjectTag
import Test262SymbolData
import Test262NumberText
import Test262Decimal
import Test262Reflexivity
import ObjectIntlOptions

/-!
Literal projection for bad receivers and valid Numbers. The double literal enters through decimal rounding. String(symbol) has a dedicated descriptive-string branch. Any prior symbol journal gives the same description when no argument was supplied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnbox
open Values Objects


open Intl.Options (ascii)
abbrev V := Objects.Value
set_option exponentiation.threshold 4096

inductive Test where
  | big | number | text
  deriving Lean.ToExpr,DecidableEq,Repr

inductive Item where
  | undef | null | flag | text | symbol | five | decimal | nan | infinity | object (big : Bool)
  deriving Lean.ToExpr,DecidableEq,Repr

def decimal := (Decimal.ofRatio true 123456789 100).getD .nan
def Item.value (sym : SymbolId) : Item → V
  | .undef => .undef
  | .null => .primitive .null
  | .flag => .primitive (.flag false)
  | .text => .primitive (.text [53])
  | .symbol => .symbol sym
  | .five => .primitive (.number (.ofNat 5))
  | .decimal => .primitive (.number IntlUnbox.decimal)
  | .nan => .primitive (.number .nan)
  | .infinity => .primitive (.number .negInfinity)
  | .object b => .object (if b then 3 else 1)

def Item.textual : Item → Text
  | .undef => ascii "undefined"
  | .null => ascii "null"
  | .flag => ascii "false"
  | .text | .five => [53]
  | .symbol => ascii "Symbol()"
  | .decimal => ascii "-1234567.89"
  | .nan => ascii "NaN"
  | .infinity => ascii "-Infinity"
  | .object _ => ascii "[object Object]"

def invalid : Test → List Item
  | .big => [.undef,.null,.flag,.text,.symbol,.five,.decimal,.nan,.infinity,.object false,.object true]
  | .number => [.undef,.null,.text,.flag,.object false]
  | .text => [.undef,.null]

def valid : List Item := [.five,.nan,.decimal,.infinity]

def issued (prior : Symbols.Pool) := Symbols.reserve (.localId 0 none) prior
structure Fresh (prior : Symbols.Pool) : Prop where
  creation : issued prior = (Symbols.next prior,.localId 0 none::prior)
  unregistered : Symbols.keyFor (issued prior).2 (issued prior).1 = none
  empty : Symbols.description (issued prior).2 (issued prior).1 = none
  string : SymbolPrototype.descriptive (Symbols.description (issued prior).2 (issued prior).1) =
    Item.symbol.textual

theorem fresh {prior} (ok : Symbols.Earlier prior) : Fresh prior := by
  have found : (Symbols.Token.allocated (.localId 0 none)).resolve (issued prior).2 =
      some (issued prior).1 := Symbols.reserved _ _
  have hit : Symbols.description (issued prior).2 (issued prior).1 = none :=
    Symbols.resolved_description found
  refine ⟨?_,Symbols.resolved_key found,hit,?_⟩
  · rw [issued,Symbols.reserve,ok.2]
  · rw [hit];rfl

theorem exactDecimal :
    Decimal.ofRatio true 123456789 100 = some decimal ∧
    NumberText.render decimal = some (ascii "-1234567.89") :=
  ⟨by kernel_rfl,by kernel_rfl⟩

end JsProof.Test262.IntlUnbox
