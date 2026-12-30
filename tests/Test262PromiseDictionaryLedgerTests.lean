import Test262Reflexivity
import Test262PromiseDictionaryLedger

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryLedger.Checks
open Objects Values


open GeneratorMeta (ascii)

open GeneratorMeta (key str num Store)
def heap : Store := ⟨[{}],()⟩
def pulses (op : PromiseDictionary.Variant) (events : List Event) :=
  (run op (begin heap) events).map Prod.fst

example : pulses .all [.close] = some [.resolve 1] := by kernel_rfl
example : pulses .all [.add (key "late"),.close] = some [.silent,.silent] := by kernel_rfl
example : pulses .all [.add (key "late"),.call 0 false .undef,.close] =
    some [.silent,.silent,.resolve 1] := by kernel_rfl
example : pulses .settled [.add (key "late"),.call 0 true (num 1),.call 0 false (num 2),
    .close,.call 0 true .undef] =
    some [.silent,.silent,.silent,.resolve 2,.silent] := by kernel_rfl
example : pulses .all [.add (key "early"),.call 0 false (num 2),.call 0 true (str "x"),.close] =
    some [.silent,.silent,.reject (str "x"),.resolve 1] := by kernel_rfl
example : pulses .settled [.add (.symbol 1),.close,.add (key "late")] = none := by kernel_rfl
example : pulses .all [.call 1 false .undef] = none := by kernel_rfl
example : pulses .all [.add (.symbol 1),.add (.symbol 1),.call 0 false .undef,.call 1 false .undef,
    .close] = none := by kernel_rfl
example : (dictionary [⟨.symbol 3,some .undef⟩,⟨key "__proto__",some (num 9)⟩,
    ⟨key "2",some (num 8)⟩]).map Object.ownKeys =
    some [key "2",key "__proto__",.symbol 3] := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryLedger.complete
#print axioms JsProof.Test262.PromiseDictionaryLedger.lifetime
#print axioms JsProof.Test262.PromiseDictionaryLedger.Played.keeps
#print axioms JsProof.Test262.PromiseDictionaryLedger.Step.finished
#print axioms JsProof.Test262.PromiseDictionaryLedger.settled_twice
end JsProof.Test262.PromiseDictionaryLedger.Checks
