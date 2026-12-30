import Test262Reflexivity
import Test262IntlDisplay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDisplay.Checks
open Objects Values



open GeneratorMeta (str)
open Objects.Intl.Options.Record (missingType accepts)

example : missingType [("type",.undef)] = true := by kernel_rfl
example : missingType [("type",str "language")] = false := by kernel_rfl
example : missingType [("style",str "not-valid")] = false := by kernel_rfl
example : accepts .display [("type",str "currency"),("languageDisplay",str "bad")] =
    false := by kernel_rfl
example : verify ⟨.display,"style",[.undef,str "long"],some [str "script",str "language"]⟩ =
    true := by kernel_rfl
example : verify ⟨.display,"style",[.undef,str "long"],some [str "script",str "month"]⟩ =
    false := by kernel_rfl

def sample (binding ctor : String) :=
  "const types=['calendar'];types.forEach(type=>{" ++
  "const obj=new Intl.DisplayNames('en',{type});" ++
  "assert(obj instanceof Intl." ++ ctor ++ ",`instance ${type}`);" ++
  "assert.sameValue(Object.getPrototypeOf(obj),Intl.DisplayNames.prototype,`proto ${" ++
  binding ++ "}`);});"

def accept (binding ctor : String) :=
  match lexAll (sample binding ctor) with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accept "type" "DisplayNames" = true := by kernel_rfl
example : accept "style" "DisplayNames" = false := by kernel_rfl
example : accept "type" "Segmenter" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Record.initialized
#print axioms JsProof.Objects.Intl.Options.Record.missing
#print axioms JsProof.Objects.Intl.Options.each
#print axioms JsProof.Test262.IntlDisplay.instanceOf
#print axioms JsProof.Test262.IntlDisplay.passBoth
end JsProof.Test262.IntlDisplay.Checks
