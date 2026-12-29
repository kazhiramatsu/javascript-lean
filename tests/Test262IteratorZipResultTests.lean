import Test262Reflexivity
import Test262IteratorZipResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorZipResult.Checks
open Objects Values



open GeneratorMeta (ascii num)

def test (keyed : Bool) : Program :=
  let items : List Input := [⟨"first",ascii "X",[num 1]⟩,⟨"second",ascii "Y",[num 6]⟩]
  ⟨keyed,[short,long,strictMode],items,ascii "begin",ascii "cycle",
    ["begin","call X next","get X.result.done","get X.result.value",
      "call Y next","get Y.result.done","get Y.result.value","cycle"].map ascii,
    ["call X next","get X.result.done","call Y return"].map ascii,
    ["call X next","get X.result.done","call Y next","get Y.result.done"].map ascii⟩

example : check (test true) short = true := by kernel_rfl
example : check (test false) long = true := by kernel_rfl
example : check (test true) strictMode = true := by kernel_rfl
example : check {test true with short := (test true).full} short = false := by kernel_rfl
example : check {test false with full := (test false).full ++ [ascii "get Y.result.value"]}
    strictMode = false := by kernel_rfl

def templateOk (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.template "start " "." ts).any List.isEmpty
  | _ => false
example : templateOk "log.push(`start ${name}.`);" = true := by kernel_rfl
example : templateOk "log.push(`start ${other}.`);" = false := by kernel_rfl
example : templateOk "log.push('start ${name}.');" = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorZipResult.passBoth
#print axioms JsProof.Test262.IteratorZipResult.verified
#print axioms JsProof.Test262.IteratorZipResult.traversed
#print axioms JsProof.Test262.IteratorZipResult.next_step
#print axioms JsProof.Test262.IteratorZipResult.guarded_calls
#print axioms JsProof.Test262.IteratorZipResult.return_access_rejected
#print axioms JsProof.Test262.IteratorZipResult.read_result

end JsProof.Test262.IteratorZipResult.Checks
