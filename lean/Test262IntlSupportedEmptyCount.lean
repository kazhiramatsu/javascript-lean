import ObjectIntlFilterVisit
import ObjectIntlTrials
import Test262IntlLanguageTagsLoop
import Test262IntlLocaleRangeNumbers
import Test262SymbolData

/-!
Every iteration resets called before the inherited getter's prefix
increment. String(options) on a symbol uses SymbolDescriptiveString,
unlike the ordinary abstract operation ToString.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedEmpty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Filter (Primitive observed zero Counted)
open Intl.Options.Trials (Input materialized)
open Symbols (firstFree)

def fresh := Symbols.reserve (.localId 0 none) []
def options : List V := [.truth,.string,.seven,.symbol].map (Primitive.value firstFree)

def message : V → Option Text
  | .symbol i => some (SymbolPrototype.descriptive (Symbols.description fresh.2 i))
  | .primitive d => IntlLocaleRange.codec.render d
  | _ => none

def expected : Primitive → String
  | .truth => "true"
  | .string => "test"
  | .seven => "7"
  | .symbol => "Symbol()"

def counter : List V → Number → Option Number
  | [],n => some n
  | _::xs,n => do counter xs (← IntlLanguageTags.increment n)

theorem counter_once (sym : SymbolId) (p : Primitive) :
    counter (zero (observed sym p)).2.extra.getters (.ofNat 0) = some (.ofNat 1) := by
  rw [(Intl.Filter.counted sym p).exactlyOne,counter,
    IntlLanguageTags.increases (i:=0) (by decide)]
  rfl

theorem rendered (p : Primitive) :
    message (p.value firstFree) = some (Intl.Options.ascii (expected p)) := by
  cases p <;> kernel_rfl

structure CheckedLoop : Prop where
  allocated : fresh.1 = firstFree
  registered : Symbols.atId firstFree fresh.2 = some (.localId 0 none)
  unnamed : Symbols.description fresh.2 firstFree = none
  distinct : ∀ w : Symbols.Constant, w.id ≠ firstFree
  visited : ∀ it, Input it options
  entered : ∀ p, Counted firstFree p
  text : ∀ p : Primitive, message (p.value firstFree) = some (Intl.Options.ascii (expected p))
  once : ∀ p, counter (zero (observed firstFree p)).2.extra.getters (.ofNat 0) = some (.ofNat 1)

theorem checked : CheckedLoop := by
  exact ⟨rfl,rfl,rfl,fun w => Symbols.fresh_distinct w _ (Nat.le_refl _),
    fun it => materialized it _ (by decide),Intl.Filter.counted _,rendered,counter_once _⟩

end JsProof.Test262.IntlSupportedEmpty
