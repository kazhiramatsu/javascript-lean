import Test262Reflexivity
import Test262TypedImmutableCreate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableCreate.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def exampleOf := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{\nvar calls=[];\nvar custom=new TA(makeCtorArg(2));\nvar ctor=function(len){calls.push(\"construct(\"+len+\")\");return custom;};\nvar a={valueOf(){calls.push(\"a.valueOf\");return 6;}};\nvar b={valueOf(){calls.push(\"b.valueOf\");return 9;}};\nassert.throws(TypeError,function(){TA.of.call(ctor,a,b);});\nassert.compareArray(calls,[\"construct(2)\"]);\n},null,[\"immutable\"]);"
example : accepts exampleOf = true := by kernel_rfl

open Assignments (ascii)

def data : IteratorData :=
  ⟨⟨ascii "7",ascii "first result"⟩,⟨ascii "!",ascii "terminal result"⟩,⟨[],[]⟩⟩

def arrayLog := [Datum.text (ascii "get source[Symbol.iterator]"),
  .text (ascii "get source.length"),.text (ascii "construct(1)")]

def iterableLog := [Datum.text (ascii "get source[Symbol.iterator]"),
  .text (ascii "call source[Symbol.iterator]"),.text (ascii "get source iterator.next"),
  .text (ascii "source iterator first result"),.text (ascii "get iterationResult.done false"),
  .text (ascii "get iterationResult.value 7"),.text (ascii "source iterator terminal result"),
  .text (ascii "get iterationResult.done true"),.text (ascii "construct(1)")]

example : verify (.from data arrayLog iterableLog) = true := by kernel_rfl
example : (exhausted data).heap.extra.pending ≠ [] := by intro bad;cases bad
example : verify (.ofItems []) = false := by kernel_rfl
example : (exhausted data).heap.extra.pending = [(18,data.spare)] := rfl
#print axioms JsProof.Test262.TypedImmutableCreate.Staged.passBoth
#print axioms JsProof.Objects.TypedArrays.Immutable.Machine.ordinary
end JsProof.Test262.TypedImmutableCreate.Checks
