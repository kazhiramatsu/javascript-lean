import Test262Reflexivity
import Test262PromiseDictionaryNative

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryNative.Checks
open Objects Values


open GeneratorMeta (ascii)

open GeneratorMeta (key num str Store)
def sample : Input :=
  {heap:=⟨[{}],()⟩
   jobs:=({} : Queue).alloc.alloc
   items:=[⟨key "x",.native 0⟩,⟨key "y",.native 1⟩]
   settle:=[(1,.fulfilled (.scalar .null)),(0,.fulfilled (.scalar (.flag true)))]}

def test : Observer := fun h r =>
  match r with
  | .fulfilled (.object id) => (h.node id).any (fun o =>
    decide (o.creationOrder = [key "x",key "y"] ∧ o.own (key "y") =
      some (.fresh (.primitive .null))))
  | _ => false

example : verify .all sample true test = true := by kernel_rfl
example : verify .settled sample true test = false := by kernel_rfl
example : verify .all {sample with settle:=[]} true test = false := by kernel_rfl
example : verify .all {sample with items:=[]} false test = true := by kernel_rfl
example : verify .all {sample with settle:=[(1,.rejected (.object 0))]} true
    (fun _ r => decide (r = .rejected (.object 0))) = true := by kernel_rfl
example : verify .settled {sample with settle:=[(1,.rejected (.object 0))]} true
    (fun _ _ => true) = false := by kernel_rfl
example : verify .all {sample with items:=[⟨key "then",.native 0⟩]} true
    (fun _ _ => true) = false := by kernel_rfl
example : verify .settled {sample with items:=[⟨key "unknown",.native 81⟩]} false test =
    false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryNative.verified
#print axioms JsProof.Test262.PromiseDictionaryNative.observed
#print axioms JsProof.Test262.PromiseDictionaryNative.guaranteed
end JsProof.Test262.PromiseDictionaryNative.Checks
