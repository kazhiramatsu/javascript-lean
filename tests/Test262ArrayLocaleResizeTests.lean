import Test262Reflexivity
import Test262ArrayLocaleResizeStage
import Test262ArrayLocaleResizeContrast

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayLocaleResize.Checks
open Objects Values
open TypedLocaleResize (Expected Hook written)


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


def invalidPlan : TypedLocaleResize.Plan :=
  ⟨⟨1,some 2⟩,IteratorStable.empty 1,none⟩

example : check invalidPlan (some []) = true := by kernel_rfl
example : check invalidPlan none = false := by kernel_rfl
example : TypedLocaleResize.check invalidPlan none = true := by kernel_rfl
example : TypedLocaleResize.check invalidPlan (some []) = false := by kernel_rfl

def obs (receiver : String) :=
  "assert.sameValue(" ++ receiver ++ ",listToString([0,0,'','']));"

example : readPiece (obs "Array.prototype.toLocaleString.call(fixedLength)") =
    some (.part (.step (.invoke .fixed (some drops)))) := by kernel_rfl
example : (readPiece (obs "fixedLength.toLocaleString()")).isSome = false := by kernel_rfl
example : (readPiece (obs "Array.prototype.toString.call(fixedLength)")).isSome = false :=
  by kernel_rfl
example : (readPiece "assert.throws(TypeError,()=>{lengthTracking.toLocaleString();});").isSome =
    false := by kernel_rfl
example : (readPiece "function listToString(list){const comma=['',''].toLocaleString();return\nlist.join(comma);}").isSome =
    false := by kernel_rfl

#print axioms JsProof.Objects.ArrayLocale.run_iff
#print axioms JsProof.Objects.ArrayLocale.Ran.unique
#print axioms JsProof.Test262.ArrayLocaleResize.Stock.join
#print axioms JsProof.Test262.ArrayLocaleResize.invalid
#print axioms JsProof.Test262.ArrayLocaleResize.transfer
#print axioms JsProof.Test262.ArrayLocaleResize.Staged.passBoth
#print axioms JsProof.Test262.ArrayLocaleResize.Contrast.no_ascii
end JsProof.Test262.ArrayLocaleResize.Checks
