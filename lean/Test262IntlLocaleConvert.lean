import Test262IntlLocaleConvertLoop
import Test262IntlLocaleConvertRead
import Test262Source

/-!
Both Script modes. The identity of the constructor for assert.throws, the locale lookup and the shared well-known symbol are fixed before executing the visits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleConvert
open Values Objects


def verify (p : Program) := decide (p = trials)

structure Passed (p : Program) : Prop where
  complete : p = trials
  selected : IntlConstruction.Selected .locale (IntlConstruction.initial .locale)
  symbolLookup : Symbols.lookup "toPrimitive" = some .toPrimitive
  constructors : Strings.Factory.declare keys 0 base = (custom,12,first) ∧
    Strings.Factory.declare keys 0 first = (wrong,14,second) ∧ custom ≠ wrong
  each : Runs p {} (finish {} p)

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨of_decide_eq_true ok,IntlConstruction.selected (by kernel_rfl),
    (Symbols.registered .toPrimitive).2,⟨rfl,rfl,by decide⟩,runs ..⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlLocaleConvert
