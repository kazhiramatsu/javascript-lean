import Test262SmTypedSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedSearch.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(view.indexOf(5,-0),+0);" = some true := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(view.lastIndexOf(5,-0),+0);" = some true := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(view.indexOf(261,-0),+0);" = some false := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(view.indexOf(5,-0),-0);" = some false := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=256;assert.sameValue(view.indexOf(0,-0),+0);" = some true := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[1]=261;assert.sameValue(view.indexOf(5,-0),+0);" = none := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(view.indexOf(5,+0),+0);" = none := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(nested.indexOf(5,-0),+0);" = none := by kernel_rfl
example : inspect "var view = new Uint8Array(2);view[0]=261;assert.sameValue(view.indexOf(5,-0),+0);" = none := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(view.includes(5,-0),+0);" = none := by kernel_rfl
example : inspect "var Uint8Array = new Uint8Array(1);Uint8Array[0]=261;assert.sameValue(Uint8Array.indexOf(5,-0),+0);" = none := by kernel_rfl
example : inspect "var view = new Uint8Array(1);view[0]=261;assert.sameValue(view.indexOf(5,-0),+0); ;" = none := by kernel_rfl

end JsProof.Test262.SmTypedSearch.Tests

#print axioms JsProof.Test262.SmTypedSearch.req
#print axioms JsProof.Test262.SmTypedSearch.site
#print axioms JsProof.Test262.SmTypedSearch.cell
#print axioms JsProof.Test262.SmTypedSearch.empty
#print axioms JsProof.Test262.SmTypedSearch.Fresh
#print axioms JsProof.Test262.SmTypedSearch.fresh
#print axioms JsProof.Test262.SmTypedSearch.numberValue
#print axioms JsProof.Test262.SmTypedSearch.Written
#print axioms JsProof.Test262.SmTypedSearch.written
#print axioms JsProof.Test262.SmTypedSearch.lex
#print axioms JsProof.Test262.SmTypedSearch.piece
#print axioms JsProof.Test262.SmTypedSearch.scheme
#print axioms JsProof.Test262.SmTypedSearch.Program
#print axioms JsProof.Test262.SmTypedSearch.method
#print axioms JsProof.Test262.SmTypedSearch.parse
#print axioms JsProof.Test262.SmTypedSearch.Program.expected
#print axioms JsProof.Test262.SmTypedSearch.Program.method
#print axioms JsProof.Test262.SmTypedSearch.Program.entry
#print axioms JsProof.Test262.SmTypedSearch.installed
#print axioms JsProof.Test262.SmTypedSearch.Program.query
#print axioms JsProof.Test262.SmTypedSearch.Lookup
#print axioms JsProof.Test262.SmTypedSearch.found
#print axioms JsProof.Test262.SmTypedSearch.positive
#print axioms JsProof.Test262.SmTypedSearch.miss
#print axioms JsProof.Test262.SmTypedSearch.equalLane
#print axioms JsProof.Test262.SmTypedSearch.answer
#print axioms JsProof.Test262.SmTypedSearch.offset
#print axioms JsProof.Test262.SmTypedSearch.single
#print axioms JsProof.Test262.SmTypedSearch.Searched
#print axioms JsProof.Test262.SmTypedSearch.result_iff
#print axioms JsProof.Test262.SmTypedSearch.signs
#print axioms JsProof.Test262.SmTypedSearch.Finished
#print axioms JsProof.Test262.SmTypedSearch.Runs
#print axioms JsProof.Test262.SmTypedSearch.approved
#print axioms JsProof.Test262.SmTypedSearch.approved_iff
#print axioms JsProof.Test262.SmTypedSearch.returned_positive
#print axioms JsProof.Test262.SmTypedSearch.Pass
#print axioms JsProof.Test262.SmTypedSearch.verified
#print axioms JsProof.Test262.SmTypedSearch.Pass.replay
