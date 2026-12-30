import Test262Reflexivity
import Test262PromiseDictionaryPending

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryPending.Checks
open Objects Values


open GeneratorMeta (ascii)

example : verify false ⟨.all,.only false,.rejected .saved⟩ = true := by kernel_rfl
example : verify false ⟨.all,.only true,.rejected .saved⟩ = true := by kernel_rfl
example : verify false ⟨.settled,.only true,.rejected .saved⟩ = false := by kernel_rfl
example : verify false ⟨.all,.only true,.rejected .fresh⟩ = false := by kernel_rfl
example : verify true ⟨.all,.only false,.rejected .saved⟩ = false := by kernel_rfl
def bindings (b : Bool) : List Binding :=
  [⟨"f","left",false⟩,⟨"g","middle",b⟩,⟨"h","right",false⟩]
def order : List Instruction :=
  [("g",.saved),("f",.literal .null),("h",.literal (.flag true))]
def views (keys : List Text) : Report :=
  .returned [.same (.parent none) (.scalar .null),.order true keys,
    .same (.property (GeneratorMeta.key "middle") none) (.localName "error")]
example : verify false ⟨.all,.many true (bindings true) order,.rejected .saved⟩ =
    true := by kernel_rfl
example : verify true ⟨.all,.many true (bindings false) order,
    views (["left","middle","right"].map ascii)⟩ = true := by kernel_rfl
example : verify true ⟨.all,.many true (bindings false) order,
    views (["middle","left","right"].map ascii)⟩ = false := by kernel_rfl

def captured (ts : String) :=
  match lexAll ts with
  | .ok tokens => (Read.declared tokens).isSome
  | _ => false
example : captured "var resolveFirst,resolveSecond,rejectThird;" = true := by kernel_rfl
example : captured "var rejectFirst; var rejectFirst; var resolveThird;" = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryPending.passBoth
#print axioms JsProof.Test262.PromiseDictionaryPending.immediate_reject
#print axioms JsProof.Test262.PromiseDictionaryPending.delayed_reject
end JsProof.Test262.PromiseDictionaryPending.Checks
