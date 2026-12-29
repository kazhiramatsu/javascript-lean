import Test262Reflexivity
import Test262IteratorZipRows

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorZipRows.Checks
open Objects Values



def accepts (group : Nat) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify group)
  | _ => false

def keyed := "var result=Array.from(Iterator.zipKeyed({c:[8],b:Object('k')}));"
def logStart := "var log=[];var iterables={get b(){log.push('x');delete iterables.a;return [7];},a:[]};Iterator.zipKeyed(iterables);"

example : accepts 1 (keyed ++ "assert.compareArray(Object.values(result[0]), [8,'k']);") = true := by kernel_rfl
example : accepts 1 (keyed ++ "assert.compareArray(Object.keys(result[0]), ['b','c']);") = false := by kernel_rfl
example : accepts 1 (logStart ++ "assert.compareArray(log,['x']);") = true := by kernel_rfl
example : accepts 1 (logStart ++ "assert.compareArray(log,[]);") = false := by kernel_rfl
example : accepts 0 "var it=Iterator.zipKeyed({a:[6]});var results=it.next().value;assert.sameValue('a' in results,true);assert.sameValue(it.next().done,true);" = true := by kernel_rfl
example : accepts 0 "var it=Iterator.zipKeyed({a:[6,4]});var results=it.next().value;assert.sameValue('a' in results,true);assert.sameValue(it.next().done,true);" = false := by kernel_rfl
example : accepts 1 "var log=[];var iterables={get b(){return\n[3];}};Iterator.zipKeyed(iterables);assert.compareArray(log,[]);" = false := by kernel_rfl
example : accepts 1 "var iterables={[symbolA]:[4]};var result=Array.from(Iterator.zipKeyed(iterables));assert.compareArray(Object.values(result[0]),[4]);" = false := by kernel_rfl

open Objects.Iteration
open GeneratorMeta (key str num)
private def idRead : Program :=
  ⟨.named .absent [⟨key "d",.getter ⟨none,.none,some [str "fresh"]⟩,false,true,false⟩],
    .next 1 true,[.plain [(key "d",str "fresh")]]⟩

example : verify 2 idRead = true := by kernel_rfl
example : verify 1 idRead = false := by kernel_rfl
example : verify 0 ⟨.positional [.array [num 3],.array [num 1]] true,
    .next 1 true,[.matrix]⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.IteratorZipRows.passBoth
#print axioms JsProof.Test262.IteratorZipRows.verified
#print axioms JsProof.Test262.IteratorZipRows.requested
#print axioms JsProof.Test262.IteratorZipRows.collected
#print axioms JsProof.Test262.IteratorZipRows.edited
#print axioms JsProof.Test262.IteratorZipRows.delete_ran
#print axioms JsProof.Test262.IteratorZipRows.inspected
#print axioms JsProof.Objects.Iteration.Zip.Consumer.copied
#print axioms JsProof.Objects.Iteration.Zip.Consumer.invoked

end JsProof.Test262.IteratorZipRows.Checks
