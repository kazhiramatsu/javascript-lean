import Test262Reflexivity
import Test262IntlConstruction

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlConstruction.Checks
open Objects Values


open GeneratorMeta (ascii)

example : verify false ⟨.display,.instanceParent .language .display⟩ = true := by kernel_rfl
example : verify false ⟨.display,.instanceParent .omitted .display⟩ = false := by kernel_rfl
example : verify false ⟨.locale,.instanceParent (.tag "de") .locale⟩ = true := by kernel_rfl
example : verify false ⟨.locale,.instanceParent (.tag "de") .list⟩ = false := by kernel_rfl
example : verify false ⟨.collator,.throws true [.empty] false⟩ = false := by kernel_rfl
example : verify false ⟨.number,.throws false [.undefinedThis] false⟩ = false := by kernel_rfl
example : verify false ⟨.dateTime,.throws false [.text []] false⟩ = false := by kernel_rfl
example : verify false ⟨.duration,.extensible .omitted true⟩ = true := by kernel_rfl
example : verify false ⟨.duration,.extensible .omitted false⟩ = false := by kernel_rfl
example : verify false ⟨.segmenter,.extensible .omitted false⟩ = false := by kernel_rfl
example : verify false ⟨.relative,.constructorParent⟩ = true := by kernel_rfl
example : verify false ⟨.plural,.back .plural⟩ = true := by kernel_rfl
example : verify false ⟨.duration,.throws true [.array (ascii "bad!")] false⟩ = true := by kernel_rfl
example : verify true ⟨.plural,.throws false [.undefinedThis] true⟩ = true := by kernel_rfl
example : verify false ⟨.plural,.throws false [.undefinedThis] true⟩ = false := by kernel_rfl
example : verify true ⟨.plural,.throws false [.undefinedThis] false⟩ = false := by kernel_rfl

def parsed (s : String) (helper := false) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

example : parsed "assert.throws(TypeError, function(){Intl.Locale(['@']);});" = true := by kernel_rfl
example : parsed "assert.throws(TypeError, function(){new Intl.Locale(['@']);});" =
    false := by kernel_rfl
example : parsed "assert.throws(TypeError, function(){Intl.Locale(['@']);});void 0;" =
    false := by kernel_rfl
example : parsed "var obj=new Intl.Locale('de');assert.sameValue(Object.getPrototypeOf(obj),Intl.Locale.prototype);" =
    true := by kernel_rfl
example : parsed "const value=new Intl.Locale('en');assert.sameValue(Object.getPrototypeOf(obj),Intl.Locale.prototype);" =
    false := by kernel_rfl
example : parsed ("assert.throws(TypeError,function(){Intl.Segmenter.call(undefined);});" ++
    "testWithIntlConstructors(function(Constructor){var obj=new Constructor();" ++
    "assert.throws(TypeError,function(){Intl.Segmenter.call(obj)});});") true = true := by kernel_rfl

#print axioms JsProof.Objects.Intl.rejectsCall_iff
#print axioms JsProof.Objects.Intl.foreign
#print axioms JsProof.Test262.IntlConstruction.registered
#print axioms JsProof.Test262.IntlConstruction.Proper.brand
#print axioms JsProof.Test262.IntlConstruction.passBoth
end JsProof.Test262.IntlConstruction.Checks
