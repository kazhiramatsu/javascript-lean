import Test262Reflexivity
import Test262IntlOrderObserver

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlOrderObserver.Checks
open Objects Values



open Objects.Intl.Options (ascii names)
open Objects.Intl.Options.Observer (events render)

def plural : Program :=
  ⟨.plural,[],(names .plural).map fun k => ascii "get options." ++ ascii k⟩
example : verify true plural = true := by kernel_rfl
example : verify false plural = false := by kernel_rfl
example : verify true { plural with expected := plural.expected.drop 1 } = false := by kernel_rfl

example : (events [("hour12",.yes),("fractionalSecondDigits",.three)]
        ["hour12","fractionalSecondDigits"]).map render =
    ["get options.hour12","get options.fractionalSecondDigits",
     "get options.fractionalSecondDigits.valueOf","call options.fractionalSecondDigits.valueOf"].map ascii :=
  by kernel_rfl

def parses (bag : String) :=
  match lexAll ("const expected=[]; const actual=[]; const options=" ++
    "TemporalHelpers.propertyBagObserver(actual,{" ++ bag ++ "},'options');" ++
    "new Intl.DateTimeFormat('en',options);assert.compareArray(actual,expected);") with
  | .ok ts => (parse ts).isSome
  | _ => false

example : parses "hour12:true," = true := by kernel_rfl
example : parses "hour12:true,hour12:true," = false := by kernel_rfl
example : parses "__proto__:undefined," = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Observer.observed
#print axioms JsProof.Objects.Intl.Options.Observer.accepted
#print axioms JsProof.Objects.Intl.Options.Observer.checked
#print axioms JsProof.Test262.IntlOrderObserver.passBoth
end JsProof.Test262.IntlOrderObserver.Checks
