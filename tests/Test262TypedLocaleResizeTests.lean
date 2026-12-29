import Test262Reflexivity
import Test262TypedLocaleResizeStage
import Test262TypedLocaleResizeContrast

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedLocaleResize.Checks
open Objects Values


def zeroes : Expected := [some 0,some 0,some 0,some 0]
def drops : Expected := [some 0,some 0,none,none]
def hook (k : Nat) (xs : Expected) : Hook := ⟨k,xs⟩

example : verify (.overridden (hook 6 zeroes) (hook 6 zeroes)) = true := by kernel_rfl
example : verify (.overridden (hook 2 drops) (hook 2 drops)) = true := by kernel_rfl
example : verify (.overridden (hook 3 drops) (hook 3 [some 0,some 0,some 0,none])) = true :=
  by kernel_rfl
example : verify (.overridden (hook 3 drops) (hook 3 drops)) = false := by kernel_rfl
example : verify (.overridden (hook 2 zeroes) (hook 2 drops)) = false := by kernel_rfl
example : verify (.overridden (hook 9 zeroes) (hook 9 zeroes)) = false := by kernel_rfl
example : written 0 drops = 2 := by kernel_rfl
example : written 0 zeroes = 4 := by kernel_rfl

example : readPiece "taWrite[2] = MayNeedBigInt(taWrite, 7);" =
    some (.step (.mutate (.fill ⟨2,some 1,.constant 7⟩))) := by kernel_rfl
example : (readPiece "assert.throws(TypeError, ()\n=> { fixedLength.toLocaleString(); });").isSome = false :=
  by kernel_rfl
example : (readPiece "assert.sameValue(lengthTracking.toLocaleString(),listToString([0,,0]));").isSome = false :=
  by kernel_rfl
example : (readPiece "Number.prototype.toLocaleString=function(){--resizeAfter;if(resizeAfter==0){rab.resize(0);}return /*\n*/ oldNumberPrototypeToLocaleString.call(this);};").isSome = false :=
  by kernel_rfl
example : (readPiece "Number.prototype.toLocaleString=function(){--resizeAfter;if(resizeAfter==0){rab.resize(0);}return oldBigIntPrototypeToLocaleString.call(this);};").isSome = false :=
  by kernel_rfl

#print axioms JsProof.Test262.TypedLocaleResize.Staged.passBoth
#print axioms JsProof.Test262.TypedLocaleResize.trigger
#print axioms JsProof.Test262.TypedLocaleResize.value_at
#print axioms JsProof.Test262.TypedLocaleResize.invalid
#print axioms JsProof.Test262.TypedLocaleResize.single
#print axioms JsProof.Test262.TypedLocaleResize.Realm.installs
#print axioms JsProof.Test262.TypedLocaleResize.Contrast.no_ascii
end JsProof.Test262.TypedLocaleResize.Checks
