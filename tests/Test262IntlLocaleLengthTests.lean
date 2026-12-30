import Test262Reflexivity
import Test262IntlLocaleLength

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleLength.Checks
open Objects Values



open GeneratorMeta (ascii)
example : verify false .getter = true := by kernel_rfl
example : verify true .getter = false := by kernel_rfl
example : verify false .conversions = true := by kernel_rfl
example : verify true (.boxed (ascii "length") (ascii "0")) = true := by kernel_rfl
example : verify true (.boxed (ascii "0") (ascii "length")) = false := by kernel_rfl
example : verify false (.boxed (ascii "length") (ascii "0")) = false := by kernel_rfl

def hit (s : String) := Id.run do
  let .ok ts := lexAll s | return false
  let some [] := Read.throws ts | return false
  return true

example : hit "(){throw new Test262Error();}" = true := by kernel_rfl
example : hit "(){throw/*\r*/new Test262Error();}" = false := by kernel_rfl
example : hit "(){throw new TypeError();}" = false := by kernel_rfl
example : Updates.first.node 15 = none := by kernel_rfl
example : Updates.afterFirst.node 16 = some marker := by kernel_rfl
example : Updates.afterSecond.node 19 = some marker := by kernel_rfl
example : Updates.afterThird.node 22 = some marker := by kernel_rfl
example : Box.getterBody 28 Box.primitive [] Box.wrapper = none := by kernel_rfl
example : Box.getterBody 29 (.object SymbolPrototype.protoId) [] Box.wrapper = none := by kernel_rfl
example : Box.last.own Assign.lengthKey = some (.accessor (some 28) none true true) := by kernel_rfl
example : Box.last.own (Assign.indexKey 0) = some (.accessor (some 29) none false false) := by kernel_rfl

#print axioms JsProof.Test262.IntlLocaleLength.passBoth
#print axioms JsProof.Objects.Intl.Resolve.missing
#print axioms JsProof.Test262.IntlLocaleLength.Box.resolved
end JsProof.Test262.IntlLocaleLength.Checks
