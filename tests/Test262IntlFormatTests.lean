import Test262IntlFormat

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlFormat.Tests
open Objects.Intl.Format

def judged (m : Mode) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => ((parse ts).map (verify m)).getD false
  | _ => false

def head (x : String) :=
  "var numbers=[" ++ x ++ "];var locales=[['ar-u-nu-arab']];var options=[{style:'percent'}];" ++
  "locales.forEach(function(locales){options.forEach(function(options){"
def mapBody (gap : String) :=
  "var referenceNumberFormat=new Intl.NumberFormat(locales,options);" ++
  "var referenceFormatted=numbers.map(referenceNumberFormat.format);" ++
  "var formatted=numbers.map(function(a){return" ++ gap ++ "a.toLocaleString(locales,options);});" ++
  "assert.compareArray(formatted,referenceFormatted,'x'+locales+'y'+(options?JSON.stringify(options):options)+'!');"
def tailText := "});});"
def numberBatch (x gap : String) := head x ++ mapBody gap ++ tailText
def callBatch := head "32,NaN,-0,-Infinity" ++ "var formatObj=new Intl.NumberFormat(locales,options);var formatFunc=formatObj.format;numbers.forEach(function(number){var referenceFormatted=formatObj.format(number);var formatted=formatFunc(number);assert.sameValue(referenceFormatted,formatted,'L='+locales+', O='+(options?JSON.stringify(options):options)+'.');});" ++ tailText

def integerBatch (n : String) :=
  "var inputs=[" ++ n ++ "];var localesInputs=[undefined];var optionsInputs=[{style:'percent'}];" ++
  "for(const locales of localesInputs){for(const options of optionsInputs){" ++
  "const optionsString=options?JSON.stringify(options):String(options);" ++
  "const referenceNumberFormat=new Intl.NumberFormat(locales,options);for(const input of inputs){" ++
  "const referenceFormatted=referenceNumberFormat.format(input);const formatted=input.toLocaleString(locales,options);" ++
  "assert.sameValue(formatted,referenceFormatted,`(Testing with locales ${locales}; options ${optionsString}.)`);}}}"

example : judged .map (numberBatch "-3.5" " ") = true := by kernel_rfl
example : judged .map (numberBatch "2" "\n") = false := by kernel_rfl
example : judged .map (numberBatch "2" "/*\r*/") = false := by kernel_rfl
example : judged .map (numberBatch "01" " ") = false := by kernel_rfl
example : judged .map (numberBatch "1. 5" " ") = false := by kernel_rfl
example : judged .map (numberBatch "1n" " ") = false := by kernel_rfl
example : judged .bound callBatch = true := by kernel_rfl
example : judged .big (integerBatch "15n,-0n") = true := by kernel_rfl
example : judged .big (integerBatch "3n,0") = false := by kernel_rfl
example : judged .big (integerBatch "3 n") = false := by kernel_rfl
example : judged .big (integerBatch "2.7n") = false := by kernel_rfl
example : judged .bound (integerBatch "1n") = false := by kernel_rfl

example : (Literal.real true 0 0).input = Input.number .negZero := by kernel_rfl
example : (Literal.big true 0).input = Input.big 0 := rfl
example : (Literal.big false 9007199254740993).input = Input.big 9007199254740993 := rfl
example : (Literal.real false 9007199254740993 0).input =
    Input.number (.ofNat 9007199254740992) := by kernel_rfl
example (d : Data) (n : Nat) :
    Matched d ⟨.japanese,.currency .franc⟩ [.big (2^n)] := matched _ _ _
example (d : Data) (x : Input) (r : Request) (i id : Nat) :
    callback d (startAt d r) (fn d r) .undef
      [x.value,Objects.ArrayCallback.indexValue i,.object id] = some (answer d r x) :=
  (matched d r [x]).mapArgs x i id
end JsProof.Test262.IntlFormat.Tests

#print axioms JsProof.Test262.IntlFormat.passBoth
#print axioms JsProof.Test262.IntlFormat.verified
