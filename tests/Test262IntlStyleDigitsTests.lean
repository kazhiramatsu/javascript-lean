import Test262IntlStyleDigits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.IntlStyleDigits.Tests
open Objects.Intl.StyleDigits
open Objects.Intl.Options (ascii)

def runSource (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def request (n c value : String) :=
  "for(const notation of [" ++ n ++ "]){for(const currency of [" ++ c ++ "]){" ++
  "let nf=new Intl.NumberFormat('en-US',{style:'currency',currency,notation});" ++
  "const resolvedOptions=nf.resolvedOptions();" ++
  "const minimumFractionDigits=resolvedOptions.minimumFractionDigits;" ++
  "const maximumFractionDigits=resolvedOptions.maximumFractionDigits;" ++
  "assert.sameValue(minimumFractionDigits,0,\"Didn't get correct minimumFractionDigits for \"+currency+' in '+notation+' notation.');" ++
  "assert.sameValue(maximumFractionDigits,notation!=='compact'?" ++ value ++
  ":0,\"Didn't get correct maximumFractionDigits for \"+currency+' in '+notation+' notation.');}}"

example : runSource (request "'scientific','compact'" "'EUR'" "3") = true := by kernel_rfl
example : verify (.grid [.engineering] [ascii "EUR"] ⟨0,ascii "compact",2,0⟩) = false := by kernel_rfl
example : verify (.grid [.compact] [ascii "EUR"] ⟨0,ascii "compact",3,1⟩) = false := by kernel_rfl
example : verify (.grid [.compact] [] ⟨0,ascii "compact",3,0⟩) = false := by kernel_rfl
example : verify (.single (ascii "DE")) = false := by kernel_rfl
example : result (fun _ => 7) .compact (ascii "JPY") = ⟨0,0⟩ := rfl
example : result (fun _ => 7) .scientific (ascii "JPY") = ⟨0,3⟩ := rfl
example : result (fun _ => 7) .omitted (ascii "JPY") = ⟨7,7⟩ := rfl

#print axioms JsProof.Objects.Intl.StyleDigits.standard
#print axioms JsProof.Objects.Intl.StyleDigits.nonstandard
#print axioms JsProof.Test262.IntlStyleDigits.constructed
#print axioms JsProof.Test262.IntlStyleDigits.equalDigits
#print axioms JsProof.Test262.IntlStyleDigits.passBoth
end JsProof.Test262.IntlStyleDigits.Tests
