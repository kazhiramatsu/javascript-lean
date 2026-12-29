import Test262Reflexivity
import Test262TypedSortDetach

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortDetach.Checks
open Objects Values



def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false



def demo (sep : String) := "testWithTypedArrayConstructors(function(TA,makeCtorArg){"
  ++ "var ta=new TA(makeCtorArg(3));var ab=ta.buffer;var called=false;"
  ++ "ta.sort(function(a,b){$DETACHBUFFER(ab);return" ++ sep
  ++ "{[Symbol.toPrimitive](){called=true;}};});assert.sameValue(true,called);"
  ++ "},null,null,['immutable']);"

example : accepts (demo " /*same line*/ ") = true := by kernel_rfl
example : accepts (demo " /*\n*/ ") = false := by kernel_rfl
example : verify ⟨4,false⟩ = false := by kernel_rfl
example : verify ⟨1,true⟩ = false := by kernel_rfl
example : verify ⟨11,true⟩ = false := by kernel_rfl

example (n : Nat) (f) (q r) : Schedule ⟨beginBuffer n f,false⟩ [q,r] ⟨endBuffer n f,true⟩ :=
  effects rfl (by intro h; cases h)
example (n : Nat) (f) : ¬ Schedule ⟨beginBuffer n f,false⟩ [] ⟨endBuffer n f,true⟩ := by
  intro h;cases silent h
example (s : State) : operations.call (frame s) (.object 1) (.object 0) [] = none := rfl

#print axioms JsProof.Test262.TypedSortDetach.compared
#print axioms JsProof.Test262.TypedSortDetach.writes
#print axioms JsProof.Test262.TypedSortDetach.verified
#print axioms JsProof.Test262.TypedSortDetach.passBoth

end JsProof.Test262.TypedSortDetach.Checks
