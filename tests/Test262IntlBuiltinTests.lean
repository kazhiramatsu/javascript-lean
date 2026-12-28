import Test262Reflexivity
import Test262IntlBuiltin

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBuiltin.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any fun p => check p.site.helper p
  | .error _ => false

theorem ordinary : accepts
    "assert.sameValue(Object.prototype.toString.call(Intl.Collator.supportedLocalesOf),\"[object Function]\");assert(Object.isExtensible(Intl.Collator.supportedLocalesOf));assert.sameValue(Object.getPrototypeOf(Intl.Collator.supportedLocalesOf),Function.prototype);assert.sameValue(Intl.Collator.supportedLocalesOf.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(Intl.Collator.supportedLocalesOf),false);" = true := by kernel_rfl

theorem standard : accepts
    "assert.sameValue(Object.prototype.toString.call(Number.prototype.toLocaleString),\"[object Function]\");assert(Object.isExtensible(Number.prototype.toLocaleString));assert.sameValue(Object.getPrototypeOf(Number.prototype.toLocaleString),Function.prototype);assert.sameValue(Number.prototype.toLocaleString.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(Number.prototype.toLocaleString),false);" = true := by kernel_rfl

theorem throwFirst : accepts
    "assert.throws(TypeError,()=>{new Intl.Segmenter.prototype.segment();});assert.sameValue(isConstructor(Intl.Segmenter.prototype.segment),false);" = true := by kernel_rfl

theorem alias : accepts
    "const formatRange=Intl.NumberFormat.prototype.formatRange;assert.sameValue(Object.prototype.toString.call(formatRange),\"[object Function]\");assert(Object.isExtensible(formatRange));assert.sameValue(Object.getPrototypeOf(formatRange),Function.prototype);assert.sameValue(formatRange.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(formatRange),false);" = true := by kernel_rfl

theorem constructorObservation : accepts
    "assert.sameValue(Object.prototype.toString.call(Intl.NumberFormat),\"[object Function]\");assert(Object.isExtensible(Intl.NumberFormat));assert.sameValue(Object.getPrototypeOf(Intl.NumberFormat),Function.prototype);" = true := by kernel_rfl

theorem wrongParent : accepts
    "assert.sameValue(Object.prototype.toString.call(Intl.Collator.supportedLocalesOf),\"[object Function]\");assert(Object.isExtensible(Intl.Collator.supportedLocalesOf));assert.sameValue(Object.getPrototypeOf(Intl.Collator.supportedLocalesOf),Object.prototype);assert.sameValue(Intl.Collator.supportedLocalesOf.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(Intl.Collator.supportedLocalesOf),false);" = false := by kernel_rfl

theorem wrongKind : accepts
    "assert.sameValue(Object.prototype.toString.call(Intl.Collator),\"[object Function]\");assert(Object.isExtensible(Intl.Collator));assert.sameValue(Object.getPrototypeOf(Intl.Collator),Function.prototype);assert.sameValue(Intl.Collator.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(Intl.Collator),false);" = false := by kernel_rfl

theorem invalidOwner : accepts
    "assert.sameValue(Object.prototype.toString.call(Intl.Number),\"[object Function]\");assert(Object.isExtensible(Intl.Number));assert.sameValue(Object.getPrototypeOf(Intl.Number),Function.prototype);assert.sameValue(Intl.Number.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(Intl.Number),false);" = false := by kernel_rfl

theorem mixed : accepts
    "assert.throws(TypeError,()=>{new Intl.Segmenter.prototype.resolvedOptions();});assert.sameValue(isConstructor(Intl.Segmenter.prototype.segment),false);" = false := by kernel_rfl

theorem lineBreak : accepts
    "assert.throws(TypeError,()\n=>{new Intl.Segmenter.prototype.segment();});assert.sameValue(isConstructor(Intl.Segmenter.prototype.segment),false);" = false := by kernel_rfl

theorem aliasScope : accepts
    "const formatRangeToParts=Intl.NumberFormat.prototype.formatRange;assert.sameValue(Object.prototype.toString.call(formatRange),\"[object Function]\");assert(Object.isExtensible(formatRange));assert.sameValue(Object.getPrototypeOf(formatRange),Function.prototype);assert.sameValue(formatRange.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(formatRange),false);" = false := by kernel_rfl

theorem unlisted : accepts
    "assert.sameValue(Object.prototype.toString.call(Intl.Segmenter.prototype.missing),\"[object Function]\");assert(Object.isExtensible(Intl.Segmenter.prototype.missing));assert.sameValue(Object.getPrototypeOf(Intl.Segmenter.prototype.missing),Function.prototype);assert.sameValue(Intl.Segmenter.prototype.missing.hasOwnProperty(\"prototype\"),false);assert.sameValue(isConstructor(Intl.Segmenter.prototype.missing),false);" = false := by kernel_rfl

theorem helperMismatch : check true ⟨.constructor "NumberFormat",.literal⟩ = false := by kernel_rfl

theorem helperRequired :
    check false ⟨.member ⟨true,"Collator",false,"supportedLocalesOf"⟩,.literal⟩ = false :=
  by kernel_rfl

end JsProof.Test262.IntlBuiltin.Controls

#print axioms JsProof.Test262.IntlBuiltin.Controls.helperMismatch
#print axioms JsProof.Test262.IntlBuiltin.Controls.helperRequired

#print axioms JsProof.Test262.IntlBuiltin.rejected
#print axioms JsProof.Test262.IntlBuiltin.listed
#print axioms JsProof.Test262.IntlBuiltin.prototype
#print axioms JsProof.Test262.IntlBuiltin.observed
#print axioms JsProof.Test262.IntlBuiltin.verified
#print axioms JsProof.Test262.IntlBuiltin.pass
#print axioms JsProof.Test262.IntlBuiltin.Controls.ordinary
#print axioms JsProof.Test262.IntlBuiltin.Controls.standard
#print axioms JsProof.Test262.IntlBuiltin.Controls.throwFirst
#print axioms JsProof.Test262.IntlBuiltin.Controls.alias
#print axioms JsProof.Test262.IntlBuiltin.Controls.constructorObservation
#print axioms JsProof.Test262.IntlBuiltin.Controls.wrongParent
#print axioms JsProof.Test262.IntlBuiltin.Controls.wrongKind
#print axioms JsProof.Test262.IntlBuiltin.Controls.invalidOwner
#print axioms JsProof.Test262.IntlBuiltin.Controls.mixed
#print axioms JsProof.Test262.IntlBuiltin.Controls.lineBreak
#print axioms JsProof.Test262.IntlBuiltin.Controls.aliasScope
#print axioms JsProof.Test262.IntlBuiltin.Controls.unlisted
