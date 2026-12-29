import Test262Reflexivity
import Test262TypedSetResize

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSetResize.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def first := "function CreateSourceProxy(length,rab,resizeAt,resizeTo){\nlet requestedIndices=[];\nreturn new Proxy({}, {get(target,prop,receiver){\nif(prop==\"length\"){return length;}\nrequestedIndices.push(prop);if(requestedIndices.length==resizeAt){rab.resize(resizeTo);}\nreturn true;\n}});\n}\nfor(let ctor of ctors){\nconst rab=CreateRabForTest(ctor);\nconst lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nconst resizeAt=2;\nconst resizeTo=2*ctor.BYTES_PER_ELEMENT;\nlengthTrackingWithOffset.set(CreateSourceProxy(3,rab,resizeAt,resizeTo));\nassert.compareArray(ToNumbers(lengthTrackingWithOffset),[1]);\nassert.compareArray(ToNumbers(new ctor(rab)),[0,1]);\n}"
example : accepts first = true := by kernel_rfl

def second := "function CreateSourceProxy(length,rab,resizeTo){\n\nreturn new Proxy({}, {get(target,prop,receiver){\nif(prop==\"length\"){rab.resize(resizeTo);return length;}\n\nreturn true;\n}});\n}\nfor(let ctor of ctors){\nconst rab=CreateRabForTest(ctor);\nconst lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\n\nconst resizeTo=5*ctor.BYTES_PER_ELEMENT;\nassert.throws(RangeError,()=>{lengthTrackingWithOffset.set(CreateSourceProxy(4,rab,resizeTo));});\n\nassert.compareArray(ToNumbers(new ctor(rab)),[0,2,4,6,0]);\n}"
example : accepts second = true := by kernel_rfl

def indexed (atWrite : Nat) (value : Nat) : Call :=
  ⟨⟨1,none⟩,some atWrite,2,3,false,some [.number (.ofNat value)],
    [.number .posZero,.number (.ofNat value)]⟩

example : (indexed 2 1).check true = true := by kernel_rfl
example : (indexed 2 1).check false = false := by kernel_rfl
example : (indexed 2 2).check true = false := by kernel_rfl

def raises (range : Bool) : Call :=
  ⟨⟨0,none⟩,none,5,5,range,none,[.number .posZero,.number (.ofNat 2),
    .number (.ofNat 4),.number (.ofNat 6),.number .posZero]⟩

example : (raises true).check false = true := by kernel_rfl
example : (raises false).check false = false := by kernel_rfl

#print axioms JsProof.Test262.TypedSetResize.Staged.passBoth
#print axioms JsProof.Test262.TypedSetResize.passBoth
#print axioms JsProof.Test262.TypedSetResize.save
#print axioms JsProof.Test262.TypedSetResize.ignored
#print axioms JsProof.Test262.TypedSetResize.execute
end JsProof.Test262.TypedSetResize.Checks
