import Test262IntlSegmentOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IntlSegmentOptions.Tests
open Objects
open Intl.Options (ascii)

def valid : Program := ⟨[ascii "word",ascii "grapheme",ascii "word"],ascii "grapheme"⟩
example : Passed valid := verified (by kernel_rfl)
example : verify ⟨[],ascii "grapheme"⟩ = false := by kernel_rfl
example : verify ⟨[ascii "word"],ascii "sentence"⟩ = false := by kernel_rfl
example : verify ⟨[ascii "letter"],ascii "grapheme"⟩ = false := by kernel_rfl
example : ReadDefault (ascii "grapheme") := missing (by kernel_rfl)

def test (slot : String) :=
  "const granularityOptions=['word'];const combinations=[];" ++
  "combinations.push([{},'grapheme',undefined,]);" ++
  "for(const granularity of granularityOptions){" ++
  "combinations.push([{granularity},granularity,undefined,]);}" ++
  "for(const [input,granularity,lineBreakStyle] of combinations){" ++
  "const segmenter=new Intl.Segmenter([],input);" ++
  "const resolvedOptions=segmenter.resolvedOptions();" ++
  "assert.sameValue(resolvedOptions." ++ slot ++ ",granularity);}"

def accepted (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepted (test "granularity") = true := by kernel_rfl
example : accepted (test "locale") = false := by kernel_rfl

end JsProof.Test262.IntlSegmentOptions.Tests

#print axioms JsProof.Test262.IntlSegmentOptions.passBoth
#print axioms JsProof.Test262.IntlSegmentOptions.verified
