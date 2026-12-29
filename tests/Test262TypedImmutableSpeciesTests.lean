import Test262Reflexivity
import Test262TypedImmutableSpecies

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableSpecies.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify



def initial : Program :=
  ⟨.map,[.text [53],.text [48]],[.text [57],.text [49]],(expected .map).map Event.label⟩

example : verify initial = true := by kernel_rfl
example : verify {initial with op:=.filter} = false := by kernel_rfl
example : verify {initial with op:=.slice} = false := by kernel_rfl
example : verify {initial with output:=[.text [57]]} = false := by kernel_rfl

example (s : State) : (finished (lookup s) 2).request = some 2 := rfl
example : (collected (.big 7)).kept = [.primitive (.big 7)] := rfl

#print axioms JsProof.Test262.TypedImmutableSpecies.passBoth
#print axioms JsProof.Objects.TypedArrays.Immutable.Create.read_only
end JsProof.Test262.TypedImmutableSpecies.Checks
