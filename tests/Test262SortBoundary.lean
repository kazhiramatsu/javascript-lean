import Test262Sort
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SortScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem duplicateVarConst : accepted "var x=[];const x=[];x.sort();" = false := by kernel_rfl

theorem duplicateConstVar : accepted "const x=[];var x=[];x.sort();" = false := by kernel_rfl

theorem constUpdate : accepted "const x=[];x=[];x.sort();" = false := by kernel_rfl

theorem comparatorUpdate : accepted "function f(x,y){return x-y;}f=3;[].sort(f);" = false := by kernel_rfl

theorem duplicateComparator : accepted "function f(x,y){return x-y;}function f(a,b){return b-a;}[].sort(f);" = false := by kernel_rfl

theorem shadowIntrinsic : accepted "const Array=[];[].sort();" = false := by kernel_rfl

theorem shadowUndefined : accepted "var undefined=3;[].sort();" = false := by kernel_rfl

theorem shadowAssert : accepted "var assert=[];[].sort();" = false := by kernel_rfl

theorem unexpectedTail : accepted "var x=[];x.sort();assert.sameValue(x.length,0);unknown();" = false := by kernel_rfl

theorem missingReturn : accepted "function f(a,b){a-b;}[].sort(f);" = false := by kernel_rfl

theorem duplicateArguments : accepted "function f(a,a){return a-a;}[].sort(f);" = false := by kernel_rfl

theorem unsupportedExpression : accepted "function f(x,y){return x+y;}[].sort(f);" = false := by kernel_rfl

theorem foreignComparison : accepted "function f(a,b){return a-x;}[].sort(f);" = false := by kernel_rfl

theorem sideEffect : accepted "function f(a,b){x[0]=1;return a-b;}[].sort(f);" = false := by kernel_rfl

theorem returnLF : accepted "function f(a,b){return\na-b;}[].sort(f);" = false := by kernel_rfl

theorem returnCR : accepted "function f(a,b){return\ra-b;}[].sort(f);" = false := by kernel_rfl

theorem returnSplit : accepted "function f(a,b){return/*\n*/a-b;}[].sort(f);" = false := by kernel_rfl

theorem throwLF : accepted "Object.defineProperty(x,'0',{get(){throw\nnew Error();}});x.sort();" = false := by kernel_rfl

theorem getterLaterSetter : accepted "Object.defineProperty(x,'0',{get(){return this.foo;},set(v){this.foo=v;x.push(1);}});x.sort();" = false := by kernel_rfl

theorem differentParam : accepted "Object.defineProperty(x,'0',{get(){return this.foo;},set(y){this.foo=v;}});x.sort();" = false := by kernel_rfl

theorem shadowV : accepted "Object.defineProperty(x,'0',{get(){return this.foo;},set(v){x[0]=v;this.foo=v;}});x.sort();" = false := by kernel_rfl

theorem resizeForeign : accepted "Object.defineProperty(x,'0',{get(){x.length=y.length+1;return 2;}});x.sort();" = false := by kernel_rfl

theorem resizeUnsafe : accepted "Object.defineProperty(x,'0',{get(){x.length=y;return 2;}});x.sort();" = false := by kernel_rfl

theorem poisonName : accepted "Object.defineProperty(x,'sort',{get(){return 1;}});x.sort();" = false := by kernel_rfl

theorem readDynamic : accepted "var x=[3,1];x['sort']();" = false := by kernel_rfl

theorem inconsistentMode : accepted "var x=[3,1];x.sort=Array.prototype.toSorted;x.sort();" = false := by kernel_rfl

theorem implicitIteration : accepted "var x=[...z];x.sort();" = false := by kernel_rfl

theorem leadingZero : accepted "var x=[01];x.sort();" = false := by kernel_rfl

theorem unclosedComment : accepted "var x=[];x.sort();/*" = false := by kernel_rfl

theorem missingSemicolon : accepted "var x=[] x.sort();" = false := by kernel_rfl

end JsProof.Test262.SortScripts.Boundary

#print axioms JsProof.Test262.SortScripts.Boundary.duplicateVarConst
#print axioms JsProof.Test262.SortScripts.Boundary.duplicateConstVar
#print axioms JsProof.Test262.SortScripts.Boundary.constUpdate
#print axioms JsProof.Test262.SortScripts.Boundary.comparatorUpdate
#print axioms JsProof.Test262.SortScripts.Boundary.duplicateComparator
#print axioms JsProof.Test262.SortScripts.Boundary.shadowIntrinsic
#print axioms JsProof.Test262.SortScripts.Boundary.shadowUndefined
#print axioms JsProof.Test262.SortScripts.Boundary.shadowAssert
#print axioms JsProof.Test262.SortScripts.Boundary.unexpectedTail
#print axioms JsProof.Test262.SortScripts.Boundary.missingReturn
#print axioms JsProof.Test262.SortScripts.Boundary.duplicateArguments
#print axioms JsProof.Test262.SortScripts.Boundary.unsupportedExpression
#print axioms JsProof.Test262.SortScripts.Boundary.foreignComparison
#print axioms JsProof.Test262.SortScripts.Boundary.sideEffect
#print axioms JsProof.Test262.SortScripts.Boundary.returnLF
#print axioms JsProof.Test262.SortScripts.Boundary.returnCR
#print axioms JsProof.Test262.SortScripts.Boundary.returnSplit
#print axioms JsProof.Test262.SortScripts.Boundary.throwLF
#print axioms JsProof.Test262.SortScripts.Boundary.getterLaterSetter
#print axioms JsProof.Test262.SortScripts.Boundary.differentParam
#print axioms JsProof.Test262.SortScripts.Boundary.shadowV
#print axioms JsProof.Test262.SortScripts.Boundary.resizeForeign
#print axioms JsProof.Test262.SortScripts.Boundary.resizeUnsafe
#print axioms JsProof.Test262.SortScripts.Boundary.poisonName
#print axioms JsProof.Test262.SortScripts.Boundary.readDynamic
#print axioms JsProof.Test262.SortScripts.Boundary.inconsistentMode
#print axioms JsProof.Test262.SortScripts.Boundary.implicitIteration
#print axioms JsProof.Test262.SortScripts.Boundary.leadingZero
#print axioms JsProof.Test262.SortScripts.Boundary.unclosedComment
#print axioms JsProof.Test262.SortScripts.Boundary.missingSemicolon
