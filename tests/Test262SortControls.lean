import Test262Sort
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SortScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem inPlace : checked r#"var x=[4,1,3];assert.sameValue(x.sort(),x);"# = some true := by kernel_rfl

theorem inPlaceWrong : checked r#"var x=[4,1,3];assert.sameValue(x.sort(),[]);"# = some false := by kernel_rfl

theorem inPlaceValue : checked r#"var x=[21,11,4,2];x.sort();assert.sameValue(x[2],21);"# = some true := by kernel_rfl

theorem inPlaceValueWrong : checked r#"var x=[21,11,4,2];x.sort();assert.sameValue(x[2],4);"# = some false := by kernel_rfl

theorem copied : checked r#"var x=[9,1];var y=x.toSorted();assert.sameValue(x[0],9);"# = some true := by kernel_rfl

theorem copiedWrong : checked r#"var x=[9,1];var y=x.toSorted();assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem copiedFirst : checked r#"var x=[9,1];var y=x.toSorted();assert.sameValue(y[0],1);"# = some true := by kernel_rfl

theorem copiedFirstWrong : checked r#"var x=[9,1];var y=x.toSorted();assert.sameValue(y[0],9);"# = some false := by kernel_rfl

theorem holeRemoved : checked r#"var x=[,1,undefined];x.sort();assert.sameValue(x.hasOwnProperty(2),false);"# = some true := by kernel_rfl

theorem holeRemovedWrong : checked r#"var x=[,1,undefined];x.sort();assert.sameValue(x.hasOwnProperty(2),true);"# = some false := by kernel_rfl

theorem definedMissing : checked r#"var x=[,1,undefined];x.sort();assert.sameValue(x.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem definedMissingWrong : checked r#"var x=[,1,undefined];x.sort();assert.sameValue(x.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem denseCopy : checked r#"var x=[,1,undefined];var y=x.toSorted();assert.sameValue(y.hasOwnProperty(2),true);"# = some true := by kernel_rfl

theorem denseCopyWrong : checked r#"var x=[,1,undefined];var y=x.toSorted();assert.sameValue(y.hasOwnProperty(2),false);"# = some false := by kernel_rfl

theorem empty : checked r#"var x=[];var y=x.toSorted();assert.sameValue(y.length,0);"# = some true := by kernel_rfl

theorem emptyWrong : checked r#"var x=[];var y=x.toSorted();assert.sameValue(y.length,1);"# = some false := by kernel_rfl

theorem inheritedSparse : checked r#"Array.prototype[1]=3;var x=[8,,];x.sort();assert.sameValue(x[0],3);"# = some true := by kernel_rfl

theorem inheritedSparseWrong : checked r#"Array.prototype[1]=3;var x=[8,,];x.sort();assert.sameValue(x[0],8);"# = some false := by kernel_rfl

theorem inheritedCopy : checked r#"Array.prototype[1]=3;var x=[8,,];var y=x.toSorted();assert.sameValue(y[0],3);"# = some true := by kernel_rfl

theorem inheritedCopyWrong : checked r#"Array.prototype[1]=3;var x=[8,,];var y=x.toSorted();assert.sameValue(y[0],8);"# = some false := by kernel_rfl

theorem inheritedNoOwn : checked r#"Array.prototype[1]=3;var x=[8,,];var y=x.toSorted();assert.sameValue(x.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem inheritedNoOwnWrong : checked r#"Array.prototype[1]=3;var x=[8,,];var y=x.toSorted();assert.sameValue(x.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem utf16Units : checked r#"var x=['\uE000','\uD800\uDC00'];x.sort();assert.sameValue(x[0],'\uD800\uDC00');"# = some true := by kernel_rfl

theorem utf16UnitsWrong : checked r#"var x=['\uE000','\uD800\uDC00'];x.sort();assert.sameValue(x[0],'\uE000');"# = some false := by kernel_rfl

theorem lexPrefix : checked r#"var x=['aa','a',''];x.sort();assert.sameValue(x[1],'a');"# = some true := by kernel_rfl

theorem lexPrefixWrong : checked r#"var x=['aa','a',''];x.sort();assert.sameValue(x[1],'aa');"# = some false := by kernel_rfl

theorem tieFlag : checked r#"var x=['true',true,1];x.sort();assert.sameValue(x[1],'true');"# = some true := by kernel_rfl

theorem tieFlagWrong : checked r#"var x=['true',true,1];x.sort();assert.sameValue(x[1],true);"# = some false := by kernel_rfl

theorem tieFlagFlip : checked r#"var x=[true,'true',1];x.sort();assert.sameValue(x[1],true);"# = some true := by kernel_rfl

theorem tieFlagFlipWrong : checked r#"var x=[true,'true',1];x.sort();assert.sameValue(x[1],'true');"# = some false := by kernel_rfl

theorem tieNumber : checked r#"var x=['2',2,11];x.sort();assert.sameValue(x[1],'2');"# = some true := by kernel_rfl

theorem tieNumberWrong : checked r#"var x=['2',2,11];x.sort();assert.sameValue(x[1],2);"# = some false := by kernel_rfl

theorem tieNull : checked r#"var x=[null,'null','x'];x.sort();assert.sameValue(x[0],null);"# = some true := by kernel_rfl

theorem tieNullWrong : checked r#"var x=[null,'null','x'];x.sort();assert.sameValue(x[0],'null');"# = some false := by kernel_rfl

theorem signedZero : checked r#"var x=[0,-0];x.sort();assert.sameValue(x[0],0);"# = some true := by kernel_rfl

theorem signedZeroWrong : checked r#"var x=[0,-0];x.sort();assert.sameValue(x[0],-0);"# = some false := by kernel_rfl

theorem numericTie : checked r#"function f(x,y){return x-y;}var a=[-0,0,3];a.sort(f);assert.sameValue(a[0],-0);"# = some true := by kernel_rfl

theorem numericTieWrong : checked r#"function f(x,y){return x-y;}var a=[-0,0,3];a.sort(f);assert.sameValue(a[0],0);"# = some false := by kernel_rfl

theorem numericUp : checked r#"function f(x,y){return x-y;}var a=[11,2,1];a.sort(f);assert.sameValue(a[1],2);"# = some true := by kernel_rfl

theorem numericUpWrong : checked r#"function f(x,y){return x-y;}var a=[11,2,1];a.sort(f);assert.sameValue(a[1],11);"# = some false := by kernel_rfl

theorem numericDown : checked r#"function f(x,y){return y-x;}var a=[11,2,1];a.sort(f);assert.sameValue(a[0],11);"# = some true := by kernel_rfl

theorem numericDownWrong : checked r#"function f(x,y){return y-x;}var a=[11,2,1];a.sort(f);assert.sameValue(a[0],2);"# = some false := by kernel_rfl

theorem numericUndefined : checked r#"function f(x,y){return y-x;}var a=[undefined,2,1];a.sort(f);assert.sameValue(a[2],undefined);"# = some true := by kernel_rfl

theorem numericUndefinedWrong : checked r#"function f(x,y){return y-x;}var a=[undefined,2,1];a.sort(f);assert.sameValue(a[2],1);"# = some false := by kernel_rfl

end JsProof.Test262.SortScripts.Controls

#print axioms JsProof.Test262.SortScripts.Controls.inPlace
#print axioms JsProof.Test262.SortScripts.Controls.inPlaceWrong
#print axioms JsProof.Test262.SortScripts.Controls.inPlaceValue
#print axioms JsProof.Test262.SortScripts.Controls.inPlaceValueWrong
#print axioms JsProof.Test262.SortScripts.Controls.copied
#print axioms JsProof.Test262.SortScripts.Controls.copiedWrong
#print axioms JsProof.Test262.SortScripts.Controls.copiedFirst
#print axioms JsProof.Test262.SortScripts.Controls.copiedFirstWrong
#print axioms JsProof.Test262.SortScripts.Controls.holeRemoved
#print axioms JsProof.Test262.SortScripts.Controls.holeRemovedWrong
#print axioms JsProof.Test262.SortScripts.Controls.definedMissing
#print axioms JsProof.Test262.SortScripts.Controls.definedMissingWrong
#print axioms JsProof.Test262.SortScripts.Controls.denseCopy
#print axioms JsProof.Test262.SortScripts.Controls.denseCopyWrong
#print axioms JsProof.Test262.SortScripts.Controls.empty
#print axioms JsProof.Test262.SortScripts.Controls.emptyWrong
#print axioms JsProof.Test262.SortScripts.Controls.inheritedSparse
#print axioms JsProof.Test262.SortScripts.Controls.inheritedSparseWrong
#print axioms JsProof.Test262.SortScripts.Controls.inheritedCopy
#print axioms JsProof.Test262.SortScripts.Controls.inheritedCopyWrong
#print axioms JsProof.Test262.SortScripts.Controls.inheritedNoOwn
#print axioms JsProof.Test262.SortScripts.Controls.inheritedNoOwnWrong
#print axioms JsProof.Test262.SortScripts.Controls.utf16Units
#print axioms JsProof.Test262.SortScripts.Controls.utf16UnitsWrong
#print axioms JsProof.Test262.SortScripts.Controls.lexPrefix
#print axioms JsProof.Test262.SortScripts.Controls.lexPrefixWrong
#print axioms JsProof.Test262.SortScripts.Controls.tieFlag
#print axioms JsProof.Test262.SortScripts.Controls.tieFlagWrong
#print axioms JsProof.Test262.SortScripts.Controls.tieFlagFlip
#print axioms JsProof.Test262.SortScripts.Controls.tieFlagFlipWrong
#print axioms JsProof.Test262.SortScripts.Controls.tieNumber
#print axioms JsProof.Test262.SortScripts.Controls.tieNumberWrong
#print axioms JsProof.Test262.SortScripts.Controls.tieNull
#print axioms JsProof.Test262.SortScripts.Controls.tieNullWrong
#print axioms JsProof.Test262.SortScripts.Controls.signedZero
#print axioms JsProof.Test262.SortScripts.Controls.signedZeroWrong
#print axioms JsProof.Test262.SortScripts.Controls.numericTie
#print axioms JsProof.Test262.SortScripts.Controls.numericTieWrong
#print axioms JsProof.Test262.SortScripts.Controls.numericUp
#print axioms JsProof.Test262.SortScripts.Controls.numericUpWrong
#print axioms JsProof.Test262.SortScripts.Controls.numericDown
#print axioms JsProof.Test262.SortScripts.Controls.numericDownWrong
#print axioms JsProof.Test262.SortScripts.Controls.numericUndefined
#print axioms JsProof.Test262.SortScripts.Controls.numericUndefinedWrong
