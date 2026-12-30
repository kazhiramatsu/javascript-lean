import Test262CommentBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CommentBinding.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);this.y/*ok*/++;assert.sameValue(isNaN(y),true);" = some true := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);var // y=9\ny; assert.sameValue(y,undefined,'bare');this.y/*ok*/++;assert.sameValue(isNaN(y),true);var string='/*a*/'/* outside\n */assert.sameValue(string,'/*a*/');\nvar string='/*a'\nassert.sameValue(string,'/*a');" = some true := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,46);var /* y=2 */ y; assert.sameValue(y, undefined);this.y/*ok*/++;assert.sameValue(isNaN(y),true);" = some false := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);var // y=9\ny; assert.sameValue(y,undefined,'bare');this.y/*ok*/++;assert.sameValue(isNaN(y),true);var string='/*a*/'/* outside\n */assert.sameValue(string,'/*a*/');\nvar string='/*a'\nassert.sameValue(string,'//a');" = some false := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);this.y/*\n*/++;assert.sameValue(isNaN(y),true);" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);this.y// comment\n++;assert.sameValue(isNaN(y),true);" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);this.y/*++;assert.sameValue(isNaN(y),true);" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var y=3; assert.sameValue(y, undefined);this.y/*ok*/++;assert.sameValue(isNaN(y),true);" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);this.x/*ok*/++;assert.sameValue(isNaN(y),true);" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);this.y/*ok*/++;assert.sameValue(isNaN(x),true);" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);var // y=9\ny; assert.sameValue(y,undefined,'bare');this.y/*ok*/++;assert.sameValue(isNaN(y),true);var string='/*a*/' assert.sameValue(string,'/*a*/');\nvar string='/*a'\nassert.sameValue(string,'/*a');" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);this.y/*ok*/++;assert.sameValue(isNaN(y),true);var string='/*a*/'/* outside\n */assert.sameValue(string,'/*a*/');\nvar string='/*a'\nassert.sameValue(string,'/*a');" = none := by kernel_rfl
example : inspect "var x=44;assert.sameValue(x,44);var /* y=2 */ y; assert.sameValue(y, undefined);var // y=9\ny; assert.sameValue(y,undefined,'bare');this.y/*ok*/++;assert.sameValue(isNaN(y),true);" = none := by kernel_rfl

end JsProof.Test262.CommentBinding.Tests

#print axioms JsProof.Test262.CommentBinding.global
#print axioms JsProof.Test262.CommentBinding.heap
#print axioms JsProof.Test262.CommentBinding.nan
#print axioms JsProof.Test262.CommentBinding.declarations
#print axioms JsProof.Test262.CommentBinding.Initialized
#print axioms JsProof.Test262.CommentBinding.initialized
#print axioms JsProof.Test262.CommentBinding.retained
#print axioms JsProof.Test262.CommentBinding.actions
#print axioms JsProof.Test262.CommentBinding.post
#print axioms JsProof.Test262.CommentBinding.Updated
#print axioms JsProof.Test262.CommentBinding.updated
#print axioms JsProof.Test262.CommentBinding.Saved
#print axioms JsProof.Test262.CommentBinding.saved
#print axioms JsProof.Test262.CommentBinding.Strings
#print axioms JsProof.Test262.CommentBinding.Program
#print axioms JsProof.Test262.CommentBinding.approved
#print axioms JsProof.Test262.CommentBinding.Observed
#print axioms JsProof.Test262.CommentBinding.evaluated
#print axioms JsProof.Test262.CommentBinding.lex
#print axioms JsProof.Test262.CommentBinding.bare
#print axioms JsProof.Test262.CommentBinding.probe
#print axioms JsProof.Test262.CommentBinding.texts
#print axioms JsProof.Test262.CommentBinding.parse
#print axioms JsProof.Test262.CommentBinding.Pass
#print axioms JsProof.Test262.CommentBinding.verified
#print axioms JsProof.Test262.CommentBinding.Pass.replay
