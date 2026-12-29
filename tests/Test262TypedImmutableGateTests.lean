import Test262Reflexivity
import Test262TypedImmutableGate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableGate.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def sample := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{\nvar ta=new TA(makeCtorArg([\"2\"]));\nassert.throws(TypeError,function(){ta.reverse();});\nassert.compareArray(ta,new TA([\"2\"]));\n},null,[\"immutable\"]);"
example : accepts sample = true := by kernel_rfl

def changed := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{\nvar ta=new TA(makeCtorArg([\"2\"]));\nassert.throws(TypeError,function(){ta.reverse();});\nassert.compareArray(ta,new TA([\"6\"]));\n},null,[\"immutable\"]);"
example : accepts changed = false := by kernel_rfl

def beforeArrow := "testWithAllTypedArrayConstructors((TA,makeCtorArg)\n=>{\nvar ta=new TA(makeCtorArg([\"2\"]));\nassert.throws(TypeError,function(){ta.reverse();});\nassert.compareArray(ta,new TA([\"2\"]));\n},null,[\"immutable\"]);"
example : accepts beforeArrow = false := by kernel_rfl

def mutable := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{\nvar ta=new TA(makeCtorArg([\"2\"]));\nassert.throws(TypeError,function(){ta.reverse();});\nassert.compareArray(ta,new TA([\"2\"]));\n},null,[\"arraybuffer\"]);"
example : accepts mutable = false := by kernel_rfl

example (w : TypedArrays.Immutable.World) :
    TypedArrays.Immutable.enter (slots .int16 0) w.load w.locked (.sort false) (.object 3)
      = .denied .comparator := rfl

def fillSource := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{\nvar calls=[];\nvar ta=new TA(makeCtorArg([\"7\"]));\nvar value={valueOf(){calls.push(\"value.valueOf\");return \"5\";}};\nvar start={valueOf(){calls.push(\"start.valueOf\");return 0;}};\nvar end={valueOf(){calls.push(\"end.valueOf\");return 1;}};\nassert.throws(TypeError,function(){ta.fill(value,start,end);});\nassert.compareArray(calls,[]);\nassert.compareArray(ta,new TA([\"7\"]));\n},null,[\"immutable\"]);"
example : accepts fillSource = true := by kernel_rfl

def missingRange := "testWithAllTypedArrayConstructors((TA,makeCtorArg)=>{\nvar calls=[];\nvar ta=new TA(makeCtorArg([\"7\"]));\nvar value={valueOf(){calls.push(\"value.valueOf\");return \"5\";}};\nvar start={valueOf(){calls.push(\"start.valueOf\");return 0;}};\nassert.throws(TypeError,function(){ta.fill(value,start,end);});\nassert.compareArray(calls,[]);\nassert.compareArray(ta,new TA([\"7\"]));\n},null,[\"immutable\"]);"
example : accepts missingRange = false := by kernel_rfl

#print axioms JsProof.Objects.TypedArrays.Immutable.Transferred.fixed
#print axioms JsProof.Test262.TypedImmutableGate.passBoth
end JsProof.Test262.TypedImmutableGate.Checks
