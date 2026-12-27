import Test262Reflexivity
import Test262AsyncClassAll
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncClassAll.Tests


open Values

private def verdict (s : String) : String := Id.run do
  let .ok input := lexAll s | return "unsupported"
  let some p := parse input | return "unsupported"
  let some m := p.run | return "blocked"
  if m.complete then return "passed"
  if m.active.reported == some false && m.active.checked == some false then
    if m.outside.any AsyncElements.Queue.complete && m.active.ledger.unhandled == [2] then
      return "detached"
    if m.outside.isNone && m.active.ledger.unhandled.isEmpty then return "failed"
  return "inconclusive"

private def src_orderedValues := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem orderedValues : verdict src_orderedValues = "passed" := by kernel_rfl

private def src_delegatedValues := "class C { m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem delegatedValues : verdict src_delegatedValues = "passed" := by kernel_rfl

private def src_outerMethod := "class C { async m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem outerMethod : verdict src_outerMethod = "passed" := by kernel_rfl

private def src_outerGenerator := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem outerGenerator : verdict src_outerGenerator = "passed" := by kernel_rfl

private def src_one := "class C { async *m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a(false)]).then(results => {assert.sameValue(results[0],false);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem one : verdict src_one = "passed" := by kernel_rfl

private def src_primitiveKinds := "class C { async m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([undefined]).next(),C.a(['ok']).next(),C.a([null]).next()]).then(results => {assert.sameValue(results[0].value,undefined);assert.sameValue(results[1].value,'ok');assert.sameValue(results[2].value,null);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem primitiveKinds : verdict src_primitiveKinds = "passed" := by kernel_rfl

private def src_wrongOrder := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],4);assert.sameValue(results[1],17);}).then($DONE,$DONE);"
theorem wrongOrder : verdict src_wrongOrder = "failed" := by kernel_rfl

private def src_wrongBox := "class C { m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,8);}).then($DONE,$DONE);"
theorem wrongBox : verdict src_wrongBox = "failed" := by kernel_rfl

private def src_lateRejection := "class C { async m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],4);assert.sameValue(results[1],4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem lateRejection : verdict src_lateRejection = "detached" := by kernel_rfl

private def src_lateYieldRejection := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,4);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem lateYieldRejection : verdict src_lateYieldRejection = "detached" := by kernel_rfl

private def src_newlineArrow := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results\n=> {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem newlineArrow : verdict src_newlineArrow = "unsupported" := by kernel_rfl

private def src_commentArrow := "class C { async m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a(17),C.a(4)]).then(results // => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem commentArrow : verdict src_commentArrow = "unsupported" := by kernel_rfl

private def src_blockArrow := "class C { m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results /* => */ {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem blockArrow : verdict src_blockArrow = "unsupported" := by kernel_rfl

private def src_commentNewline := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results /*\n*/=> {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem commentNewline : verdict src_commentNewline = "unsupported" := by kernel_rfl

private def src_duplicateArrow := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);v => v;"
theorem duplicateArrow : verdict src_duplicateArrow = "unsupported" := by kernel_rfl

private def src_lineReturn := "class C { m(){return 42;} static async #a(value){return\nawait value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem lineReturn : verdict src_lineReturn = "unsupported" := by kernel_rfl

private def src_linePublic := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return\nawait this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem linePublic : verdict src_linePublic = "unsupported" := by kernel_rfl

private def src_lineYield := "class C { async *m(){return 42;} static async *#a(value){yield\n* await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem lineYield : verdict src_lineYield = "unsupported" := by kernel_rfl

private def src_lineAsync := "class C { async *m(){return 42;} static async\n*#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem lineAsync : verdict src_lineAsync = "unsupported" := by kernel_rfl

private def src_unawaited := "class C { async m(){return 42;} static async #a(value){return value;} static async a(value){return await this.#a(value);} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem unawaited : verdict src_unawaited = "unsupported" := by kernel_rfl

private def src_mixed := "class C { m(){return 42;} static async *#a(value){yield * value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem mixed : verdict src_mixed = "unsupported" := by kernel_rfl

private def src_ownMethod := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem ownMethod : verdict src_ownMethod = "unsupported" := by kernel_rfl

private def src_unknown := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#b(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem unknown : verdict src_unknown = "unsupported" := by kernel_rfl

private def src_wrongCall := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([c.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongCall : verdict src_wrongCall = "unsupported" := by kernel_rfl

private def src_extraArg := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17,4),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem extraArg : verdict src_extraArg = "unsupported" := by kernel_rfl

private def src_extraArrayElement := "class C { m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17,4]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem extraArrayElement : verdict src_extraArrayElement = "unsupported" := by kernel_rfl

private def src_missingNext := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem missingNext : verdict src_missingNext = "unsupported" := by kernel_rfl

private def src_missingLabel := "class C { m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem missingLabel : verdict src_missingLabel = "unsupported" := by kernel_rfl

private def src_repeatedObservation := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[0],4);}).then($DONE,$DONE);"
theorem repeatedObservation : verdict src_repeatedObservation = "unsupported" := by kernel_rfl

private def src_unobserved := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);}).then($DONE,$DONE);"
theorem unobserved : verdict src_unobserved = "unsupported" := by kernel_rfl

private def src_wrongHandler := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongHandler : verdict src_wrongHandler = "unsupported" := by kernel_rfl

private def src_lostInnerThrow := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){return}}Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem lostInnerThrow : verdict src_lostInnerThrow = "unsupported" := by kernel_rfl

private def src_dangling := "class C { async m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);$DONE();"
theorem dangling : verdict src_dangling = "unsupported" := by kernel_rfl

private def src_injectedAsync := "var Promise={};class C { m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem injectedAsync : verdict src_injectedAsync = "unsupported" := by kernel_rfl

private def src_strictReserved := "class C { m(){return 42;} static async # a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem strictReserved : verdict src_strictReserved = "unsupported" := by kernel_rfl

private def src_awaitParam := "class C { m(){return 42;} static async *#a(await){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.all([C.a([17]).next(),C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);"
theorem awaitParam : verdict src_awaitParam = "unsupported" := by kernel_rfl

private def src_badAll := "class C { m(){return 42;} static async #a(value){return await value;} static async a(value){return await this.#a(value);} } var c=new C(); assert.sameValue(c.m(),42);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true});Promise.race([C.a(17),C.a(4)]).then(results => {assert.sameValue(results[0],17);assert.sameValue(results[1],4);}).then($DONE,$DONE);"
theorem badAll : verdict src_badAll = "unsupported" := by kernel_rfl

private def src_sparse := "class C { async *m(){return 42;} static async *#a(value){yield * await value;} static get a(){return this.#a;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m'));assert.sameValue(c.m,C.prototype.m);verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true});c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}Promise.all([C.a([17]).next(),,C.a([4]).next()]).then(results => {assert.sameValue(results[0].value,17);assert.sameValue(results[1].value,4);}).then($DONE,$DONE);}return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem sparse : verdict src_sparse = "unsupported" := by kernel_rfl

theorem noOverwrite (x y : Datum) :
    fill y 0 [some x,none] = some (false,[some x,none]) := rfl

theorem outOfOrder (x y : Datum) :
    fill y 1 [none,none] = some (true,[none,some y]) ∧
    fill x 0 [none,some y] = some (true,[some x,some y]) := ⟨rfl,rfl⟩

theorem noHole (x : Datum) :
    matchesAll [none,some x] [.undef,x] = false := rfl

theorem noOverflow (x : Datum) : fill x 2 [none,none] = none := rfl

theorem independent (x y z : Datum) :
    fill z 1 [some x,some y] = some (false,[some x,some y]) := rfl

end JsProof.Test262.AsyncClassAll.Tests

#print axioms JsProof.Test262.AsyncClassAll.Input
#print axioms JsProof.Test262.AsyncClassAll.lexAll
#print axioms JsProof.Test262.AsyncClassAll.Flavor
#print axioms JsProof.Test262.AsyncClassAll.Layout
#print axioms JsProof.Test262.AsyncClassAll.Call
#print axioms JsProof.Test262.AsyncClassAll.Client
#print axioms JsProof.Test262.AsyncClassAll.Program
#print axioms JsProof.Test262.AsyncClassAll.Layout.select
#print axioms JsProof.Test262.AsyncClassAll.Layout.addForwarder
#print axioms JsProof.Test262.AsyncClassAll.noBreak
#print axioms JsProof.Test262.AsyncClassAll.takePrivate
#print axioms JsProof.Test262.AsyncClassAll.awaitBody
#print axioms JsProof.Test262.AsyncClassAll.procedure
#print axioms JsProof.Test262.AsyncClassAll.members
#print axioms JsProof.Test262.AsyncClassAll.take
#print axioms JsProof.Test262.AsyncClassAll.literal
#print axioms JsProof.Test262.AsyncClassAll.request
#print axioms JsProof.Test262.AsyncClassAll.requests
#print axioms JsProof.Test262.AsyncClassAll.comparisons
#print axioms JsProof.Test262.AsyncClassAll.close
#print axioms JsProof.Test262.AsyncClassAll.initial
#print axioms JsProof.Test262.AsyncClassAll.prelude
#print axioms JsProof.Test262.AsyncClassAll.observer
#print axioms JsProof.Test262.AsyncClassAll.parse
#print axioms JsProof.Test262.AsyncClassAll.installPublic
#print axioms JsProof.Test262.AsyncClassAll.installForwarder
#print axioms JsProof.Test262.AsyncClassAll.instantiate
#print axioms JsProof.Test262.AsyncClassAll.Ready
#print axioms JsProof.Test262.AsyncClassAll.ready
#print axioms JsProof.Test262.AsyncClassAll.direct
#print axioms JsProof.Test262.AsyncClassAll.Direct
#print axioms JsProof.Test262.AsyncClassAll.direct_sound
#print axioms JsProof.Test262.AsyncClassAll.Direct.brand
#print axioms JsProof.Test262.AsyncClassAll.Pending
#print axioms JsProof.Test262.AsyncClassAll.Argument
#print axioms JsProof.Test262.AsyncClassAll.issue
#print axioms JsProof.Test262.AsyncClassAll.Issued
#print axioms JsProof.Test262.AsyncClassAll.issued
#print axioms JsProof.Test262.AsyncClassAll.Issued.fresh
#print axioms JsProof.Test262.AsyncClassAll.unitValue
#print axioms JsProof.Test262.AsyncClassAll.Pending.read
#print axioms JsProof.Test262.AsyncClassAll.Pending.read_own
#print axioms JsProof.Test262.AsyncClassAll.Pending.suspend
#print axioms JsProof.Test262.AsyncClassAll.Pending.yielded
#print axioms JsProof.Test262.AsyncClassAll.Slots
#print axioms JsProof.Test262.AsyncClassAll.vacant
#print axioms JsProof.Test262.AsyncClassAll.cell
#print axioms JsProof.Test262.AsyncClassAll.fill
#print axioms JsProof.Test262.AsyncClassAll.initially
#print axioms JsProof.Test262.AsyncClassAll.fill_open
#print axioms JsProof.Test262.AsyncClassAll.already_called
#print axioms JsProof.Test262.AsyncClassAll.fill_frame
#print axioms JsProof.Test262.AsyncClassAll.fill_once
#print axioms JsProof.Test262.AsyncClassAll.matchesAll
#print axioms JsProof.Test262.AsyncClassAll.matchesAll_iff
#print axioms JsProof.Test262.AsyncClassAll.Work
#print axioms JsProof.Test262.AsyncClassAll.Ledger
#print axioms JsProof.Test262.AsyncClassAll.Pending.input
#print axioms JsProof.Test262.AsyncClassAll.Pending.inner
#print axioms JsProof.Test262.AsyncClassAll.Pending.yieldBox
#print axioms JsProof.Test262.AsyncClassAll.awaited
#print axioms JsProof.Test262.AsyncClassAll.launchOne
#print axioms JsProof.Test262.AsyncClassAll.arguments
#print axioms JsProof.Test262.AsyncClassAll.Submitted
#print axioms JsProof.Test262.AsyncClassAll.submitted
#print axioms JsProof.Test262.AsyncClassAll.Submitted.count
#print axioms JsProof.Test262.AsyncClassAll.subscribe
#print axioms JsProof.Test262.AsyncClassAll.Batch
#print axioms JsProof.Test262.AsyncClassAll.reserved
#print axioms JsProof.Test262.AsyncClassAll.begin
#print axioms JsProof.Test262.AsyncClassAll.begun
#print axioms JsProof.Test262.AsyncClassAll.undef
#print axioms JsProof.Test262.AsyncClassAll.Batch.store
#print axioms JsProof.Test262.AsyncClassAll.Batch.forward
#print axioms JsProof.Test262.AsyncClassAll.Batch.first
#print axioms JsProof.Test262.AsyncClassAll.Batch.unwrapped
#print axioms JsProof.Test262.AsyncClassAll.Batch.yielded
#print axioms JsProof.Test262.AsyncClassAll.Batch.observe
#print axioms JsProof.Test262.AsyncClassAll.aggregate
#print axioms JsProof.Test262.AsyncClassAll.Batch.commit
#print axioms JsProof.Test262.AsyncClassAll.Batch.compare
#print axioms JsProof.Test262.AsyncClassAll.Batch.notify
#print axioms JsProof.Test262.AsyncClassAll.Batch.audit
#print axioms JsProof.Test262.AsyncClassAll.Batch.deliver
#print axioms JsProof.Test262.AsyncClassAll.Batch.collect
#print axioms JsProof.Test262.AsyncClassAll.perform
#print axioms JsProof.Test262.AsyncClassAll.Batch.commit_frame
#print axioms JsProof.Test262.AsyncClassAll.Batch.commit_writes
#print axioms JsProof.Test262.AsyncClassAll.Batch.compare_success
#print axioms JsProof.Test262.AsyncClassAll.Batch.detached_failure
#print axioms JsProof.Test262.AsyncClassAll.Phase
#print axioms JsProof.Test262.AsyncClassAll.Work.phase
#print axioms JsProof.Test262.AsyncClassAll.Machine
#print axioms JsProof.Test262.AsyncClassAll.attach
#print axioms JsProof.Test262.AsyncClassAll.resume
#print axioms JsProof.Test262.AsyncClassAll.service
#print axioms JsProof.Test262.AsyncClassAll.Machine.setJobs
#print axioms JsProof.Test262.AsyncClassAll.advance
#print axioms JsProof.Test262.AsyncClassAll.advance_fifo
#print axioms JsProof.Test262.AsyncClassAll.drain
#print axioms JsProof.Test262.AsyncClassAll.Runs
#print axioms JsProof.Test262.AsyncClassAll.drain_iff
#print axioms JsProof.Test262.AsyncClassAll.Runs.append
#print axioms JsProof.Test262.AsyncClassAll.between
#print axioms JsProof.Test262.AsyncClassAll.waves
#print axioms JsProof.Test262.AsyncClassAll.plan
#print axioms JsProof.Test262.AsyncClassAll.Machine.complete
#print axioms JsProof.Test262.AsyncClassAll.Client.nestedChain
#print axioms JsProof.Test262.AsyncClassAll.Program.order
#print axioms JsProof.Test262.AsyncClassAll.Program.assertions
#print axioms JsProof.Test262.AsyncClassAll.Program.react
#print axioms JsProof.Test262.AsyncClassAll.Program.initialize
#print axioms JsProof.Test262.AsyncClassAll.Program.start
#print axioms JsProof.Test262.AsyncClassAll.Program.run
#print axioms JsProof.Test262.AsyncClassAll.Program.check
#print axioms JsProof.Test262.AsyncClassAll.compared
#print axioms JsProof.Test262.AsyncClassAll.notified
#print axioms JsProof.Test262.AsyncClassAll.resolved
#print axioms JsProof.Test262.AsyncClassAll.Runs.afterElements
#print axioms JsProof.Test262.AsyncClassAll.last_jobs
#print axioms JsProof.Test262.AsyncClassAll.Runs.ordered
#print axioms JsProof.Test262.AsyncClassAll.attached
#print axioms JsProof.Test262.AsyncClassAll.reported
#print axioms JsProof.Test262.AsyncClassAll.host_report
#print axioms JsProof.Test262.AsyncClassAll.beforeReport
#print axioms JsProof.Test262.AsyncClassAll.unfinished
#print axioms JsProof.Test262.AsyncClassAll.nested_schedule
#print axioms JsProof.Test262.AsyncClassAll.Runs.host_before_check
#print axioms JsProof.Test262.AsyncClassAll.during
#print axioms JsProof.Test262.AsyncClassAll.Program.reacted
#print axioms JsProof.Test262.AsyncClassAll.Program.Started
#print axioms JsProof.Test262.AsyncClassAll.Program.started
#print axioms JsProof.Test262.AsyncClassAll.Program.Execution
#print axioms JsProof.Test262.AsyncClassAll.Program.Success
#print axioms JsProof.Test262.AsyncClassAll.Program.run_iff
#print axioms JsProof.Test262.AsyncClassAll.Program.Execution.unique
#print axioms JsProof.Test262.AsyncClassAll.Program.check_iff
#print axioms JsProof.Test262.AsyncClassAll.Program.Success.post
#print axioms JsProof.Test262.AsyncClassAll.Pass
#print axioms JsProof.Test262.AsyncClassAll.pass
#print axioms JsProof.Test262.AsyncClassAll.Pass.checked
#print axioms JsProof.Test262.AsyncClassAll.Pass.completed
#print axioms JsProof.Test262.AsyncClassAll.Batch.duplicate
#print axioms JsProof.Test262.AsyncClassAll.Batch.last_fresh
#print axioms JsProof.Test262.AsyncClassAll.Tests.orderedValues
#print axioms JsProof.Test262.AsyncClassAll.Tests.delegatedValues
#print axioms JsProof.Test262.AsyncClassAll.Tests.outerMethod
#print axioms JsProof.Test262.AsyncClassAll.Tests.outerGenerator
#print axioms JsProof.Test262.AsyncClassAll.Tests.one
#print axioms JsProof.Test262.AsyncClassAll.Tests.primitiveKinds
#print axioms JsProof.Test262.AsyncClassAll.Tests.wrongOrder
#print axioms JsProof.Test262.AsyncClassAll.Tests.wrongBox
#print axioms JsProof.Test262.AsyncClassAll.Tests.lateRejection
#print axioms JsProof.Test262.AsyncClassAll.Tests.lateYieldRejection
#print axioms JsProof.Test262.AsyncClassAll.Tests.newlineArrow
#print axioms JsProof.Test262.AsyncClassAll.Tests.commentArrow
#print axioms JsProof.Test262.AsyncClassAll.Tests.blockArrow
#print axioms JsProof.Test262.AsyncClassAll.Tests.commentNewline
#print axioms JsProof.Test262.AsyncClassAll.Tests.duplicateArrow
#print axioms JsProof.Test262.AsyncClassAll.Tests.lineReturn
#print axioms JsProof.Test262.AsyncClassAll.Tests.linePublic
#print axioms JsProof.Test262.AsyncClassAll.Tests.lineYield
#print axioms JsProof.Test262.AsyncClassAll.Tests.lineAsync
#print axioms JsProof.Test262.AsyncClassAll.Tests.unawaited
#print axioms JsProof.Test262.AsyncClassAll.Tests.mixed
#print axioms JsProof.Test262.AsyncClassAll.Tests.ownMethod
#print axioms JsProof.Test262.AsyncClassAll.Tests.unknown
#print axioms JsProof.Test262.AsyncClassAll.Tests.wrongCall
#print axioms JsProof.Test262.AsyncClassAll.Tests.extraArg
#print axioms JsProof.Test262.AsyncClassAll.Tests.extraArrayElement
#print axioms JsProof.Test262.AsyncClassAll.Tests.missingNext
#print axioms JsProof.Test262.AsyncClassAll.Tests.missingLabel
#print axioms JsProof.Test262.AsyncClassAll.Tests.repeatedObservation
#print axioms JsProof.Test262.AsyncClassAll.Tests.unobserved
#print axioms JsProof.Test262.AsyncClassAll.Tests.wrongHandler
#print axioms JsProof.Test262.AsyncClassAll.Tests.lostInnerThrow
#print axioms JsProof.Test262.AsyncClassAll.Tests.dangling
#print axioms JsProof.Test262.AsyncClassAll.Tests.injectedAsync
#print axioms JsProof.Test262.AsyncClassAll.Tests.strictReserved
#print axioms JsProof.Test262.AsyncClassAll.Tests.awaitParam
#print axioms JsProof.Test262.AsyncClassAll.Tests.badAll
#print axioms JsProof.Test262.AsyncClassAll.Tests.sparse
#print axioms JsProof.Test262.AsyncClassAll.Tests.noOverwrite
#print axioms JsProof.Test262.AsyncClassAll.Tests.outOfOrder
#print axioms JsProof.Test262.AsyncClassAll.Tests.noHole
#print axioms JsProof.Test262.AsyncClassAll.Tests.noOverflow
#print axioms JsProof.Test262.AsyncClassAll.Tests.independent
