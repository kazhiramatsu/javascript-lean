import Test262Reflexivity
import Test262AsyncDispose

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncDispose.Checks
open Objects Values



open GeneratorMeta (ascii)
def count (n : Nat) := Datum.number (.ofNat n)
example : verify .request (.call (.method false) [.flag true,count 0]) = true := by kernel_rfl
example : verify .request (.call (.method true) [.flag true,count 1]) = false := by kernel_rfl
example : verify .request (.call .getter [count 1]) = true := by kernel_rfl
example : verify .request (.call .thrown [count 1]) = true := by kernel_rfl
example : verify .request (.call .rejected [count 1]) = true := by kernel_rfl
example : verify .request (.call .rejected [count 0]) = false := by kernel_rfl
example : verify .surface .instance = true := by kernel_rfl
example : verify .surface (.typeOf (ascii "function")) = true := by kernel_rfl
example : verify .request (.typeOf (ascii "function")) = false := by kernel_rfl
example : verify .descriptor (.probe none (.descriptor none true false true)) = true := by kernel_rfl
example : verify .descriptor (.probe (some (ascii "length"))
    (.descriptor (some (count 1)) false false true)) = false := by kernel_rfl
example : verify .descriptor (.probe (some (ascii "name"))
    (.descriptor (some (.text (ascii "[Symbol.asyncDispose]"))) false false true)) = true := by kernel_rfl

def parsed (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).isSome
  | _ => false

def source (gap : String) := "async function *generator(){}const AsyncIteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf(generator.prototype))" ++ gap ++ "assert.sameValue(typeof AsyncIteratorPrototype[Symbol.asyncDispose],'mismatch');"
example : parsed (source "/*\\n*/") = false := by kernel_rfl
example : parsed (source "/*\n*/") = true := by kernel_rfl
example : parsed ("async\nfunction *generator(){}" ++ source ";") = false := by kernel_rfl
example : Read.abrupt false [⟨.word "throw",0,false⟩,⟨.word "new",6,true⟩,
    ⟨.word "CatchError",10,false⟩,⟨.lp,20,false⟩,⟨.rp,21,false⟩,⟨.semi,22,false⟩] = none := by kernel_rfl
example : Plan.getter.order ≠ Plan.rejected.order := by decide

#print axioms JsProof.Objects.Iteration.AsyncDispose.request_iff
#print axioms JsProof.Objects.Iteration.AsyncDispose.Requested.synchronous
#print axioms JsProof.Test262.AsyncDispose.fresh
#print axioms JsProof.Test262.AsyncDispose.assigned
#print axioms JsProof.Test262.AsyncDispose.thrown
#print axioms JsProof.Test262.AsyncDispose.deliver
#print axioms JsProof.Test262.AsyncDispose.wrapped
#print axioms JsProof.Test262.AsyncDispose.launch_iff
#print axioms JsProof.Test262.AsyncDispose.Drained.unique
#print axioms JsProof.Test262.AsyncDispose.Ran.history
#print axioms JsProof.Test262.AsyncDispose.Pass
#print axioms JsProof.Test262.AsyncDispose.passBoth
end JsProof.Test262.AsyncDispose.Checks
