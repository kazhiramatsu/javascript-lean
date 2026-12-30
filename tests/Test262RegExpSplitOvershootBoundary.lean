import Test262RegExpSplitOvershoot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitOvershoot.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSplitOvershoot.lexAll s | return false
  return (RegExpSplitOvershoot.parse ts).isSome

theorem excluded_wrong_ctor : admitted r#"var root={get factory(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 5;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"b");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = false := by kernel_rfl
theorem excluded_bad_key : admitted r#"var root={get constructor(){return {get [Symbol.match](){return function(){return {get lastIndex(){return 5;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"b");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = false := by kernel_rfl
theorem excluded_this_set : admitted r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 5;},set lastIndex(ignore){this.saved = ignore;},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"b");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 5;},set lastIndex(ignore){},exec(){return [];}};};}};}};var Symbol=RegExp.prototype[Symbol.split].call(root,"b");assert.sameValue(Symbol.length,2);assert.sameValue(Symbol[0],"");assert.sameValue(Symbol[1],"");"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var root={get constructor(){return {get [Symbol.species](){return
function(){return {get lastIndex(){return 5;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"b");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = false := by kernel_rfl
theorem excluded_skipped : admitted r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 5;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"b");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[2],"");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitOvershoot.Boundary.excluded_wrong_ctor
#print axioms JsProof.Test262.RegExpSplitOvershoot.Boundary.excluded_bad_key
#print axioms JsProof.Test262.RegExpSplitOvershoot.Boundary.excluded_this_set
#print axioms JsProof.Test262.RegExpSplitOvershoot.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitOvershoot.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpSplitOvershoot.Boundary.excluded_skipped

end JsProof.Test262.RegExpSplitOvershoot.Boundary
