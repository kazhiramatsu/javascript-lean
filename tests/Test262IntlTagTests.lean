import Test262Reflexivity
import Test262IntlTag

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTag.Checks
open Objects Values


open GeneratorMeta (ascii)

def customs (last : String) : Program :=
  ⟨.prototype .relative,[.display .original (ascii "[object Intl.RelativeTimeFormat]"),
   .change (ascii "Custom"),.lookup (some (ascii "Custom")),
   .display (.fresh (.tag "en")) (ascii "[object Custom]"),.remove false,.lookup none,
   .display .original (ascii "[object Object]"),.display (.fresh .omitted) (ascii last)]⟩

example : verify (customs "[object Object]") = true := by kernel_rfl
example : verify (customs "[object Custom]") = false := by kernel_rfl
example : verify ⟨.namespaceObject,[.display .direct (ascii "[object Intl]"),
  .change [233],.display .original (ascii "[object " ++ [233] ++ ascii "]"),
  .remove true,.display .direct (ascii "[object Object]")]⟩ = true := by kernel_rfl
example : verify ⟨.prototype .number,[.display .direct (ascii "[object Intl.NumberFormat]")]⟩ =
  false := by kernel_rfl
example : verify ⟨.prototype .locale,[.display (.fresh .omitted) (ascii "[object Intl.Locale]")]⟩ =
  false := by kernel_rfl
example : verify ⟨.prototype .dateTime,[.remove false,.lookup (some (ascii "Intl.DateTimeFormat"))]⟩ =
  false := by kernel_rfl
example : verify ⟨.prototype .segmenter,[.change [],.display .original (ascii "[object ]")]⟩ =
  true := by kernel_rfl

def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

def update (s : String) :=
  accepts ("Object.defineProperty(Intl.Locale.prototype,Symbol.toStringTag,{value:'z',});" ++
    "assert.sameValue(Object.prototype.toString.call(new Intl." ++ s ++ "('de')),'[object z]');")
example : update "Locale" = true := by kernel_rfl
example : update "ListFormat" = false := by kernel_rfl
example : accepts ("assert(delete Intl[Symbol.toStringTag]);" ++
   "assert.sameValue(Intl.toString(),'[object Object]');") = true := by kernel_rfl
example : accepts ("delete Intl[Symbol.iterator];" ++
   "assert.sameValue(Intl.toString(),'[object Object]');") = false := by kernel_rfl
example : accepts "delete Intl[Symbol.toStringTag];" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Label.inherited
#print axioms JsProof.Objects.Intl.Label.fallback
#print axioms JsProof.Test262.IntlTag.passBoth
end JsProof.Test262.IntlTag.Checks
