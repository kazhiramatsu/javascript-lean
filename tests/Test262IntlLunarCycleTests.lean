import Test262IntlLunarCycle

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
open JsProof.Test262 JsProof.Objects
namespace YearCycleExamples
open Intl.LunarCycle Intl.Options
example : name 2020 = [0x5e9a,0x5b50] := by kernel_rfl
example : name 2019 = name 2079 := by kernel_rfl
example : picked = some 2019 := by kernel_rfl
example : Passed .components (.components (actual true)) := verified (by kernel_rfl)
example : verify .components (.components (actual false)) = false := by kernel_rfl
example : verify .counts (.components (actual true)) = false := by kernel_rfl
example : Passed .counts .counts := verified rfl
example : Passed .whole (.whole [0x5df1,0x4ea5,0x5e74] [50,48,49,57,0x5df1,0x4ea5,0x5e74]) :=
  verified (by kernel_rfl)
example : verify .whole (.whole [0x5df1,0x4ea5,0x5e74] [50,48,49,56,0x5df1,0x4ea5,0x5e74]) =
    false := by kernel_rfl
example : IntlLunarCycle.lexAll "\"庚子年\"" =
    .ok [⟨.str [0x5e9a,0x5b50,0x5e74],false⟩] := by kernel_rfl
end YearCycleExamples

#print axioms JsProof.Test262.IntlLunarCycle.passBoth
#print axioms JsProof.Test262.IntlLunarCycle.verified
#print axioms JsProof.Objects.Intl.LunarCycle.received
#print axioms JsProof.Objects.Intl.LunarCycle.fixed
#print axioms JsProof.Objects.Intl.LunarCycle.shifted
#print axioms JsProof.Objects.Intl.LunarCycle.walk
#print axioms JsProof.Objects.Intl.LunarCycle.listed
#print axioms JsProof.Objects.Intl.LunarCycle.counted
#print axioms JsProof.Objects.Intl.LunarCycle.counts
#print axioms JsProof.Objects.Intl.LunarCycle.verified
