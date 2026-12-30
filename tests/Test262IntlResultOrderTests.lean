import Test262Reflexivity
import Test262IntlResultOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlResultOrder.Checks
open Objects Values



open Objects.Intl.ResultTable
open Objects.Intl.Options (ascii)

def ask (f : Form) (keys : List String) : Program := ⟨f,keys.map ascii⟩

example : verify .direct (ask .list ["style"]) = true := by kernel_rfl
example : verify .direct (ask .relative ["numeric","numberingSystem"]) = true := by kernel_rfl
example : verify .direct (ask .word ["locale"]) = false := by kernel_rfl
example : verify .direct (ask .word ["granularity"]) = true := by kernel_rfl
example : verify .direct (ask .currency ["currencySign","minimumSignificantDigits",
    "notation","roundingMode"]) = true := by kernel_rfl
example : verify .direct (ask .currency ["unit"]) = false := by kernel_rfl
example : verify .direct (ask .currency ["currency","minimumFractionDigits"]) = false := by kernel_rfl
example : verify .direct (ask .currency ["roundingMode","notation"]) = false := by kernel_rfl
example : verify .notation (ask .significant ["notation","maximumSignificantDigits",
    "pluralCategories"]) = true := by kernel_rfl
example : verify .notation (ask .significant ["compactDisplay"]) = false := by kernel_rfl
example : verify .direct (ask .significant ["notation"]) = false := by kernel_rfl
example : verify .matched (ask .digits ["minute","fractionalSecondDigits"]) = true := by kernel_rfl
example : verify .matched (ask .dayPeriod ["hourCycle","dayPeriod","hour"]) = true := by kernel_rfl
example : verify .extensions (ask .collate ["caseFirst"]) = true := by kernel_rfl
example : verify .direct (ask .collate ["caseFirst"]) = false := by kernel_rfl
example : verify .matched (ask .calendar ["dateStyle"]) = false := by kernel_rfl

def restricted : Host := ⟨fun s => decide (s = "kf"),fun name => decide (name = ascii "year")⟩

example : ¬ Assumption (ask .collate ["numeric"]) restricted .extensions :=
  fun bad => Bool.false_ne_true (bad _ (.tail _ (.head _)))
example : ¬ Assumption (ask .calendar ["hour12"]) restricted .matched :=
  fun bad => Bool.false_ne_true (bad _ (.tail _ (.head _)))
example (payload : Payload) :
    (result payload (Form.calendar.keys restricted)).own (.string (ascii "hour12")) = none :=
  absent rfl (layout .calendar) payload
example (payload : Payload) :
    (result payload (Form.collate.keys restricted)).own (.string (ascii "numeric")) = none :=
  absent rfl (layout .collate) payload

def readOk (s : String) := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return verify .direct p

def request (fields step : String) :=
  "const options=new Intl.ListFormat().resolvedOptions();const expected=['locale'," ++ fields ++
  "];let actual=Object.getOwnPropertyNames(options);assert(actual.indexOf('locale')>-1);" ++
  "for(var i=1;i<expected.length;" ++ step ++ "){assert(actual.indexOf(expected[i-1])<" ++
  "actual.indexOf(expected[i]),`\"${expected[i-1]}\" precedes \"${expected[i]}\"`);}"

example : readOk (request "'style'" "i++") = true := by kernel_rfl
example : readOk (request "'style','type'" "i++") = false := by kernel_rfl
example : readOk (request "'style'" "i/*\n*/++") = false := by kernel_rfl
example : readOk (request "'style'" "i++" ++ "actual.pop();") = false := by kernel_rfl

#print axioms JsProof.Test262.IntlResultOrder.passBoth
#print axioms JsProof.Objects.Intl.ResultTable.Ordered.necessary
#print axioms JsProof.Objects.Intl.ResultTable.absent
#print axioms JsProof.Objects.Intl.ResultTable.digit_bounds
#print axioms JsProof.Test262.IntlResultOrder.Passed.unconditional
#print axioms JsProof.Objects.Intl.ResultTable.Execution.counted
end JsProof.Test262.IntlResultOrder.Checks
