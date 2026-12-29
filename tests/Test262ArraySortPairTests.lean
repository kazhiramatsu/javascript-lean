import Test262Reflexivity
import Test262ArraySortPair

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySortPair.Checks
open Objects Values

def accepts (calls : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).any (verify calls)
  | _ => false

example : accepts false "var global=this;[9,3].sort(function(x,y){'use strict';if(this===global){throw new Test262Error('escaped');}if(this!==undefined){throw new Test262Error('receiver'+' found '+this);}return x-y;});" = true := by kernel_rfl
example : accepts false "var global=this;[9,3].sort(function(x,y){'use\\x20strict';if(this===global){throw new Test262Error('escaped');}if(this!==undefined){throw new Test262Error('receiver'+' found '+this);}return x-y;});" = false := by kernel_rfl
example : accepts true "var counter=0;var object={toString:function(){counter++;return 'same';}};[object,object].sort();if(counter<2){throw new Test262Error('bad'+(counter));}" = true := by kernel_rfl
example : accepts true "var counter=0;var object={toString:function(){counter/*\n*/++;return 'same';}};[object,object].sort();if(counter<2){throw new Test262Error('bad'+(counter));}" = false := by kernel_rfl

example : verify false (.numeric 9 9) = true := by kernel_rfl
example : verify true (.numeric 7 0) = false := by kernel_rfl
example : verify true (.calls [] 3) = false := by kernel_rfl
example : verify false (.calls [] 2) = false := by kernel_rfl

example : count (2^53-1) 3 = 2^53 := by kernel_rfl
example : count 0 3 = 6 := by kernel_rfl
example : (Number.ofNat (count 0 0)).lt (.ofNat 2) = true := fails_empty

#print axioms JsProof.Test262.ArraySortPair.passBoth
#print axioms JsProof.Test262.ArraySortPair.passOne
#print axioms JsProof.Test262.ArraySortPair.sloppy_would_fail
#print axioms JsProof.Test262.ArraySortPair.threshold
#print axioms JsProof.Test262.ArraySortPair.bumped
#print axioms JsProof.Test262.ArraySortPair.conversion
end JsProof.Test262.ArraySortPair.Checks
