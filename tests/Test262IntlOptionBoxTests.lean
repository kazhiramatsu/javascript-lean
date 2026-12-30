import Test262Reflexivity
import Test262IntlOptionBox

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlOptionBox.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.OptionBox
open Intl.Options (field)
open Intl.Filter (State Memory)

example (id : SymbolId) : (ready true .symbol id).extra.slot = some (8,.symbol id) := rfl
example : (ready false .foo 0).node 8 = some (hint 2 (ascii "foo")) := rfl
example : Specimen.foo.material.own Assign.lengthKey ≠ none := by intro bad;cases bad
example : vacant (field "length") = false := by kernel_rfl
example : vacant (field "0") = false := by kernel_rfl
example (id : SymbolId) (call : Calls State) :
    Get call (ready true .text id) 8 (field "numeric") (.object 8) 3
      (.normal (datum "auto"),ready true .text id) := (optionsIn true .text id).numeric call

example : root.own (field "style") = some (.data (datum "short") false false false) :=
  by kernel_rfl

example : Specimen.value 0 .symbol ≠ Specimen.value 1 .symbol :=
  (paired .date .symbol).distinct rfl

example : NumberText.render (.ofNat 7) = some [55] :=
  exactNumbers (n:=.ofNat 7) (s:=[55]) (by kernel_rfl)

example (id : SymbolId) (h : Memory) :
    Strings.Creation.convert render h true (.supplied (.symbol id) none) = some (.typeError,h) :=
  rfl

def tokenizes (s : String) (w : Read.Words) :=
  match lexAll s with
  | .ok ts => (PromiseMethod.take w ts).any List.isEmpty
  | _ => false

example : tokenizes "[Symbol(), Object(Symbol())]" (Read.specimen .symbol) = true := by kernel_rfl
example : tokenizes "[Symbol(), Object()]" (Read.specimen .symbol) = false := by kernel_rfl
example : tokenizes "['foo',new String('foo')]" (Read.specimen .foo) = true := by kernel_rfl
example : tokenizes "['foo','foo']" (Read.specimen .foo) = false := by kernel_rfl

#print axioms JsProof.Test262.IntlOptionBox.passBoth
end JsProof.Test262.IntlOptionBox.Checks
