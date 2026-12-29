import Test262Reflexivity
import Test262UsingThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingThrow.Checks
open Objects Values


def a : Block := ⟨.fresh,.empty,.empty⟩
def b : Block := ⟨.empty,.fresh,.empty⟩
def c : Block := ⟨.empty,.empty,.fresh⟩
def d : Block := ⟨.named "error1",.named "error2",.named "error3"⟩

-- Each asserted rejection observes its own callback and constructor identity.
example : verify true ⟨true,.series b c a⟩ = true := by kernel_rfl
example : verify false ⟨false,.series a b c⟩ = true := by kernel_rfl
example : verify true ⟨true,.series ⟨.fresh,.fresh,.empty⟩ a b⟩ = false := by kernel_rfl
example : verify false ⟨false,.series ⟨.empty,.empty,.empty⟩ a b⟩ = false := by kernel_rfl
example : verify true ⟨true,.chain d "error1" "error2" "error3"⟩ = true := by kernel_rfl
example : verify false ⟨false,.chain d "error2" "error1" "error3"⟩ = false := by kernel_rfl

def ending (s : String) : Bool :=
  match lexAll s with
  | .ok t => (Read.ending false t).isSome
  | _ => false

example : ending "throw new MyError();}" = true := by kernel_rfl
example : ending "throw/*\n*/new MyError();}" = false := by kernel_rfl
example : ending "throw new Error();}" = false := by kernel_rfl

def catchTest (s : String) : Bool :=
  let src := "class MyError extends Error{} const error1=new MyError(); " ++
    "const error2=new MyError();const error3=new MyError();try{" ++
    "using _1={[Symbol.dispose](){throw error3;}};" ++
    "using _2={[Symbol.dispose](){throw error1;}};throw error2;}catch(e){" ++
    "assert(e instanceof SuppressedError);assert.sameValue(e.error," ++ s ++
    ");assert(e.suppressed instanceof SuppressedError);assert.sameValue(e.suppressed.error,error1);" ++
    "assert.sameValue(e.suppressed.suppressed,error2);}"
  match lexAll src with
  | .ok ts => (parse ts).any (verify false)
  | _ => false

example : catchTest "error3" = true := by kernel_rfl
example : catchTest "error1" = false := by kernel_rfl

#print axioms JsProof.Test262.UsingThrow.passBoth
#print axioms JsProof.Test262.UsingThrow.triple
end JsProof.Test262.UsingThrow.Checks
