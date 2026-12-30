import Test262Reflexivity
import Test262IntlSubclassMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSubclassMethod.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.SubclassMethod

example (now : Dates.CallNow.Reading) :
    Compared (.getter .date) (items now (.getter .date)) :=
  (verified (p:=.getter .date) rfl now).2

example (xs : List Objects.Value) :
    (Intl.Bound.remember .number 1 14 (right .number xs)).2.extra.captures 15 ≠
      some (.number,10) := by
  intro wrong
  have exactSlot := (captures .number xs).2.2.2.1
  cases exactSlot.symm.trans wrong

example (h : Heap Unit) (args : List Objects.Value)
    (call : BoundForward.Call Unit) :
    (binding 14).invoke call h .undef args = call h 4 (.object 14) args := rfl

example : ArraySort.sorted (key (fun _ => 4)) [.object 18,.object 17] =
    some [.object 18,.object 17] := by kernel_rfl

example : (NumericText.toNumber (ascii atom)).map Number.negate ≠
    some (Number.fromMagnitude true 0x40fe240c9fbe76ca) := by
  rw [rounded]
  decide

example : ¬Dates.Canonical.Parsed (ascii whenText) (.finite (stamp + 1)) := by
  intro other
  have e := Dates.Canonical.unique parsed other
  cases e

def accepts (wanted : Read.Words) (s : String) :=
  match lexAll s with
  | .ok ts => (PromiseMethod.take wanted ts).any List.isEmpty
  | _ => false

def amount := accepts [.minus,.word "#fraction",.comma]
example : amount "-123456.789," = true := by kernel_rfl
example : amount "-123456.790," = false := by kernel_rfl
example : amount "-123456.7890," = false := by kernel_rfl
example : amount "-123456.789n," = false := by kernel_rfl
example : amount "-#fraction," = false := by kernel_rfl

def arrow := accepts (Read.apply .plural "p" false)
example : arrow "a.map(p.select.bind(p));" = true := by kernel_rfl
example : arrow "a.map(p.select.bind(q));" = false := by kernel_rfl
example : arrow "a.map(p.select);" = false := by kernel_rfl
def order := accepts (Read.apply (.getter .collator) "c" true)
example : order "a.slice().sort(c.compare);" = true := by kernel_rfl
example : order "a.sort(c.compare);" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlSubclassMethod.passBoth
#print axioms JsProof.Objects.ArrayCallback.DenseMap.execute
end JsProof.Test262.IntlSubclassMethod.Checks
