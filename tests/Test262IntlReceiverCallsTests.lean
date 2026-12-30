import Test262Reflexivity
import Test262IntlReceiverCalls

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlReceiverCalls.Checks
open Objects Values




open GeneratorMeta (ascii)

def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

example : accepts "assert.throws(TypeError,()=>Intl.Collator.prototype.compare('☃','e'),'guard');" = true :=
  by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Intl.Collator.prototype.compare('x','y'),'bad');" = false :=
  by kernel_rfl
example : accepts "assert.throws(TypeError,()/*\n*/=>Intl.NumberFormat.prototype.format(0),'bad');" = false :=
  by kernel_rfl
def declaration := "var resolvedOptions=Intl.DisplayNames.prototype.resolvedOptions;"
def use := "assert.throws(TypeError,function(){resolvedOptions.call(dtf);},'brand');"
def create := "var dtf=new Intl.DateTimeFormat();"
example : accepts (declaration ++ create ++ use) = true := by kernel_rfl
example : accepts (declaration ++ use ++ create) = false := by kernel_rfl
example : accepts ("let formatRange=Intl.DateTimeFormat.prototype.formatRange;" ++
    "let d1=new Date('invalid');let d2=new Date('2001-01-01');" ++
    "assert.throws(TypeError,function(){formatRange.call(false,d1,d2);},'before');") = true :=
  by kernel_rfl
example : verify (.nested .dateFormat .dateResult [.array,.literal,.text (ascii "x"),.null]) = true :=
  by kernel_rfl
example : verify (.nested .collate .collateResult [.null,.symbol]) = false := by kernel_rfl
example : verify (.single .numberFormat [.array,.literal,.symbol]) = true := by kernel_rfl
example : verify (.single .dateFormat [.foreignDate]) = false := by kernel_rfl
example : verify (.calls .displayResult none [⟨.viaCall,.foreignDate⟩]) = true := by kernel_rfl
example : accepts ("const invalidTargets=[null,Symbol()];" ++
    "const fn=Intl.NumberFormat.prototype.formatToParts;" ++
    "invalidTargets.forEach(target=>{assert.throws(TypeError,()=>fn.call(target)," ++
    "`Calling formatToParts on ${String(target)} should throw a TypeError.`);});") = true :=
  by kernel_rfl
example : accepts ("var functions={'compare getter':Object.getOwnPropertyDescriptor(" ++
    "Intl.Collator.prototype,'compare').get,resolvedOptions: Intl.Collator.prototype.resolvedOptions};" ++
    "var invalidTargets=[true,{},[]];Object.getOwnPropertyNames(functions).forEach(function(functionName){" ++
    "var f=functions[functionName];invalidTargets.forEach(function(target){" ++
    "assert.throws(TypeError,function(){f.call(target);}," ++
    "'Calling '+functionName+' on '+target+' was not rejected.');});});") = true :=
  by kernel_rfl
example : verify (.getter .dateFormat) = true := by kernel_rfl
example : verify (.single .numberResult [.array,.amount 0,.literal]) = true := by kernel_rfl
example : verify (.calls .dateParts none [⟨.viaCall,.clock⟩]) = true := by kernel_rfl
example : verify (.calls .displayResult none [⟨.local,.ctor⟩]) = false := by kernel_rfl
#print axioms JsProof.Test262.IntlReceiverCalls.passBoth
end JsProof.Test262.IntlReceiverCalls.Checks
