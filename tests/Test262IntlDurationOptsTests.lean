import Test262Reflexivity
import Test262IntlDurationOpts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationOpts.Checks
open Objects Values

open Intl.Options (ascii)

def recognized (s : String) : Option Program := do
  let .ok ts := lexAll s | none
  parse ts

example : recognized "testOption(Intl.DurationFormat,'weeks','string',['long','short','narrow'],'short');" =
    some [.weeks] := by kernel_rfl
example : recognized "testOption(Intl.DurationFormat,'weeks','string',['long','short','narrow'],'long');" =
    none := by kernel_rfl
example : recognized "testOption(Intl.DurationFormat,'minutes','string',['long','short','narrow'],'short');" =
    none := by kernel_rfl
example : verify [.weeks] = false := by kernel_rfl
example : verify all = true := by kernel_rfl
example : gate false = true := by kernel_rfl
example : gate true = false := by kernel_rfl
example : run .minutes true = false := by kernel_rfl
example : run .minutes false = true := by kernel_rfl
example : checks false .nanoseconds ⟨.text (ascii "2-digit"),.failure⟩ = true := by kernel_rfl
example : checks false .seconds ⟨.text (ascii "2-digit"),.failure⟩ = false := by kernel_rfl
example : checks false .seconds ⟨.minusOne,.success (ascii "-1")⟩ = false := by kernel_rfl
example : checks false .milliseconds ⟨.method (ascii "long"),.success (ascii "long")⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationOpts.passBoth
#print axioms JsProof.Test262.IntlDurationOpts.different
end JsProof.Test262.IntlDurationOpts.Checks
