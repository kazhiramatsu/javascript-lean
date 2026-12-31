import Test262IntlCollatorEqual

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.IntlCollatorEqual.Tests

def simple := "var collator=new Intl.Collator();var pairs=[['é','e\\u0301']];" ++
  "var i;for(i=0;i<pairs.length;i++){var pair=pairs[i];" ++
  "assert.sameValue(collator.compare(pair[0],pair[1]),0,'Collator.compare considers '+" ++
  "pair[0]+' ('+toU(pair[0])+') ≠ '+pair[1]+' ('+toU(pair[1])+').');}" ++
  "function toU(s){var result='';var escape='\\\\u0000';var i;" ++
  "for(i=0;i<s.length;i++){var hex=s.charCodeAt(i).toString(16);" ++
  "result+=escape.substring(0,escape.length-hex.length)+hex;}return"

def run (endLine : String) : Bool :=
  match lexAll (simple ++ endLine) with
  | .ok ts => ((parse ts).map verify).getD false
  | _ => false

example : run " result;}" = true := by kernel_rfl
example : run "/*\n*/ result;}" = false := by kernel_rfl
example : verify [([0xAC01],[0x1100,0x1161,0x11A8])] = true := by kernel_rfl
example : verify [([0xFB01],[102,105])] = false := by kernel_rfl
example : verify [([0xD800],[0xFFFD])] = false := by kernel_rfl
example : verify [([0x41],[0x41])] = false := by kernel_rfl
example : verify [([0xD840,0xDC00],[0xD840,0xDC01])] = false := by kernel_rfl
example : (Values.Number.ofNat 0).negate.sameValue (Values.Number.ofNat 0) = false :=
  by kernel_rfl
example : verify [] = false := by kernel_rfl
example : escaped [0xD801,0xDC00] = [92,117,100,56,48,49,92,117,100,99,48,48] :=
  by kernel_rfl

end JsProof.Test262.IntlCollatorEqual.Tests

#print axioms JsProof.Test262.IntlCollatorEqual.passBoth
#print axioms JsProof.Test262.IntlCollatorEqual.verified
