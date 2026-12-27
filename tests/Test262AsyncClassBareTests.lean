import Test262Reflexivity
import Test262AsyncClassBare
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClassBare.Tests

private def verdict (s : String) : String := Id.run do
  let .ok input := AsyncClassAll.lexAll s | return "unsupported"
  let some f := parse input | return "unsupported"
  let some m := f.program.run | return "blocked"
  if m.complete then return "passed"
  if m.active.reported == some false && m.active.checked == some false &&
      m.outside.isNone && m.active.ledger.unhandled.isEmpty then return "failed"
  return "inconclusive"

private def src_orderedValues := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem orderedValues : verdict src_orderedValues = "passed" := by kernel_rfl

private def src_delegatedValues := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem delegatedValues : verdict src_delegatedValues = "passed" := by kernel_rfl

private def src_wrongOrder := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],4);assert.sameValue(results[1],17);}).then($DONE,$DONE);"
theorem wrongOrder : verdict src_wrongOrder = "failed" := by kernel_rfl

private def src_wrongBox := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,8);}).then($DONE,$DONE);"
theorem wrongBox : verdict src_wrongBox = "failed" := by kernel_rfl

private def src_lineReturn := "class C { static async #a(value){return\nawait value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem lineReturn : verdict src_lineReturn = "unsupported" := by kernel_rfl

private def src_extraArg := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17,4),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem extraArg : verdict src_extraArg = "unsupported" := by kernel_rfl

private def src_extraArrayElement := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([17,4]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem extraArrayElement : verdict src_extraArrayElement = "unsupported" := by kernel_rfl

private def src_missingLabel := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem missingLabel : verdict src_missingLabel = "unsupported" := by kernel_rfl

private def src_repeatedObservation := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[0],4);}).then($DONE,$DONE);"
theorem repeatedObservation : verdict src_repeatedObservation = "unsupported" := by kernel_rfl

private def src_unobserved := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);}).then($DONE,$DONE);"
theorem unobserved : verdict src_unobserved = "unsupported" := by kernel_rfl

private def src_helperRequired := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem helperRequired : verdict src_helperRequired = "unsupported" := by kernel_rfl

private def src_outer := "class C { async m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem outer : verdict src_outer = "unsupported" := by kernel_rfl

private def src_extraProbe := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); verifyProperty(C,'a',{});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem extraProbe : verdict src_extraProbe = "unsupported" := by kernel_rfl

private def src_extraField := "class C { field=0; static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem extraField : verdict src_extraField = "unsupported" := by kernel_rfl

private def src_missingNext := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([17]),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem missingNext : verdict src_missingNext = "unsupported" := by kernel_rfl

private def src_badAll := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.race([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem badAll : verdict src_badAll = "unsupported" := by kernel_rfl

private def src_sparse := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([,C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem sparse : verdict src_sparse = "unsupported" := by kernel_rfl

private def src_wrongHandler := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,assert);"
theorem wrongHandler : verdict src_wrongHandler = "unsupported" := by kernel_rfl

private def src_wrongBindings := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([c.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem wrongBindings : verdict src_wrongBindings = "unsupported" := by kernel_rfl

private def src_wrongArrow := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results /*\n*/=> {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem wrongArrow : verdict src_wrongArrow = "unsupported" := by kernel_rfl

private def src_dangling := "class C { static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE); c"
theorem dangling : verdict src_dangling = "unsupported" := by kernel_rfl

private def src_ordinaryMethod := "class C { ordinary(){} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem ordinaryMethod : verdict src_ordinaryMethod = "unsupported" := by kernel_rfl

private def src_primitiveKinds := "class C { static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); Promise.all([C.a([null]).next(),C.a(['text']).next()]).then(results => {assert.sameValue(results[0].value,null);assert.sameValue(results[1].value,'text');}).then($DONE,$DONE);"
theorem primitiveKinds : verdict src_primitiveKinds = "passed" := by kernel_rfl

end JsProof.Test262.AsyncClassBare.Tests

#print axioms JsProof.Test262.AsyncClassBare.Tokens
#print axioms JsProof.Test262.AsyncClassBare.File
#print axioms JsProof.Test262.AsyncClassBare.File.program
#print axioms JsProof.Test262.AsyncClassBare.File.check
#print axioms JsProof.Test262.AsyncClassBare.parse
#print axioms JsProof.Test262.AsyncClassBare.Frame
#print axioms JsProof.Test262.AsyncClassBare.Frame.refl
#print axioms JsProof.Test262.AsyncClassBare.Frame.trans
#print axioms JsProof.Test262.AsyncClassBare.Frame.binding
#print axioms JsProof.Test262.AsyncClassBare.Frame.privateSlot
#print axioms JsProof.Test262.AsyncClassBare.issue_frame
#print axioms JsProof.Test262.AsyncClassBare.submitted_frame
#print axioms JsProof.Test262.AsyncClassBare.begin_frame
#print axioms JsProof.Test262.AsyncClassBare.perform_frame
#print axioms JsProof.Test262.AsyncClassBare.service_frame
#print axioms JsProof.Test262.AsyncClassBare.runs_frame
#print axioms JsProof.Test262.AsyncClassBare.Prepared
#print axioms JsProof.Test262.AsyncClassBare.started_frame
#print axioms JsProof.Test262.AsyncClassBare.execution_frame
#print axioms JsProof.Test262.AsyncClassBare.aggregate_frame
#print axioms JsProof.Test262.AsyncClassBare.File.frame
#print axioms JsProof.Test262.AsyncClassBare.Pass
#print axioms JsProof.Test262.AsyncClassBare.pass
#print axioms JsProof.Test262.AsyncClassBare.Pass.checked
#print axioms JsProof.Test262.AsyncClassBare.Pass.completed
#print axioms JsProof.Test262.AsyncClassBare.Tests.orderedValues
#print axioms JsProof.Test262.AsyncClassBare.Tests.delegatedValues
#print axioms JsProof.Test262.AsyncClassBare.Tests.wrongOrder
#print axioms JsProof.Test262.AsyncClassBare.Tests.wrongBox
#print axioms JsProof.Test262.AsyncClassBare.Tests.lineReturn
#print axioms JsProof.Test262.AsyncClassBare.Tests.extraArg
#print axioms JsProof.Test262.AsyncClassBare.Tests.extraArrayElement
#print axioms JsProof.Test262.AsyncClassBare.Tests.missingLabel
#print axioms JsProof.Test262.AsyncClassBare.Tests.repeatedObservation
#print axioms JsProof.Test262.AsyncClassBare.Tests.unobserved
#print axioms JsProof.Test262.AsyncClassBare.Tests.helperRequired
#print axioms JsProof.Test262.AsyncClassBare.Tests.outer
#print axioms JsProof.Test262.AsyncClassBare.Tests.extraProbe
#print axioms JsProof.Test262.AsyncClassBare.Tests.extraField
#print axioms JsProof.Test262.AsyncClassBare.Tests.missingNext
#print axioms JsProof.Test262.AsyncClassBare.Tests.badAll
#print axioms JsProof.Test262.AsyncClassBare.Tests.sparse
#print axioms JsProof.Test262.AsyncClassBare.Tests.wrongHandler
#print axioms JsProof.Test262.AsyncClassBare.Tests.wrongBindings
#print axioms JsProof.Test262.AsyncClassBare.Tests.wrongArrow
#print axioms JsProof.Test262.AsyncClassBare.Tests.dangling
#print axioms JsProof.Test262.AsyncClassBare.Tests.ordinaryMethod
#print axioms JsProof.Test262.AsyncClassBare.Tests.primitiveKinds
