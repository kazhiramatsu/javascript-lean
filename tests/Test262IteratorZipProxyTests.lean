import Test262Reflexivity
import Test262IteratorZipProxy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorZipProxy.Checks
open Objects Values



open GeneratorMeta (V ascii num str)

private def trial (mode : V) (padding : Bool) : Trial :=
  ⟨mode,ascii "m",ascii "p",if padding then ["m","p","x"].map ascii else ["m","x"].map ascii⟩

example : verify (.options (ascii "x") [trial .undef false,trial (str "longest") true]) = true := by kernel_rfl
example : verify (.options (ascii "x") [trial .undef true]) = false := by kernel_rfl
example : verify (.options (ascii "x") [trial (str "longest") false]) = false := by kernel_rfl
example : (rejected true [num 2] initial).isSome = true := by kernel_rfl
example : (rejected true [.undef] initial).isSome = false := by kernel_rfl

private def tag : Labels := ⟨ascii "A",ascii "B",ascii "C",ascii "D"⟩
private def expected : List Text :=
  ["A::Symbol(Symbol.iterator)","A::next","step","B::Symbol(Symbol.iterator)",
   "B::next","step","C::Symbol(Symbol.iterator)","step","D::Symbol(Symbol.iterator)",
   "D::next","step"].map ascii
example : verify (.inputs false [] tag (ascii "step") expected) = true := by kernel_rfl
example : verify (.inputs false [] tag (ascii "step") (expected ++ [ascii "A::return"])) = false :=
  by kernel_rfl

def keyTrace : Option (List Text) := do
  let (target,t) := initial.allocate (IteratorZip.root.put (GeneratorMeta.key "z") (.fresh .undef))
  let (i,h) := proxy t target (.record (ascii "outer"))
  let final ← expect true false i .undef h
  return final.extra.log.reverse

example : keyTrace = some (["outer::[[OwnPropertyKeys]]}", "outer::[[GetOwnProperty]](z)",
    "outer::[[Get]](z)"].map ascii) := by kernel_rfl

#print axioms JsProof.Test262.IteratorZipProxy.passBoth
#print axioms JsProof.Test262.IteratorZipProxy.mirror_trap
#print axioms JsProof.Test262.IteratorZipProxy.verified
#print axioms JsProof.Test262.IteratorZipProxy.reject_each
#print axioms JsProof.Test262.IteratorZipProxy.correct_self
#print axioms JsProof.Test262.IteratorZipProxy.forwarded
#print axioms JsProof.Test262.IteratorZipProxy.displayed_iterator

end JsProof.Test262.IteratorZipProxy.Checks
