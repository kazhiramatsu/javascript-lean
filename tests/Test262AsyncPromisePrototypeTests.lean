import Test262Reflexivity
import Test262AsyncPromisePrototype
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromisePrototype.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  let some s := f.run | return "blocked"
  if s.complete then return "passed"
  if s.last.verdict == .failure then return "failed"
  if s.last.verdict == .duplicate then return "duplicate"
  return "unconfirmed"

private def src_resolve := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem resolve : verdict src_resolve = "passed" := by kernel_rfl

private def src_getter := "var value={};var promise;try{Object.defineProperty(Array.prototype,'then',{get:function(){throw value;},configurable:true});promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){if(x!==value){$DONE('wrong value');return;}$DONE();});"
theorem getter : verdict src_getter = "passed" := by kernel_rfl

private def src_setter := "Object.defineProperty(Array.prototype,0,{set(){throw new Test262Error('invoked');}});Promise.allSettled([42]).then(function(){$DONE();},$DONE);"
theorem setter : verdict src_setter = "passed" := by kernel_rfl

private def src_fresh := "Object.defineProperty(Array.prototype,0,{set(){throw new Test262Error('invoked');}});Promise.allSettled([null]).then(function(){$DONE();},$DONE);"
theorem fresh : verdict src_fresh = "passed" := by kernel_rfl

private def src_alternative := "var value={};var promise;try{Object.defineProperty(Array.prototype,'then',{get:function(){throw value;},configurable:true});promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){assert.sameValue(x,value);}).then($DONE,$DONE);"
theorem alternative : verdict src_alternative = "passed" := by kernel_rfl

private def src_wrongThrow := "var value={};var promise;try{Object.defineProperty(Array.prototype,'then',{get:function(){throw value;},configurable:true});promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem wrongThrow : verdict src_wrongThrow = "failed" := by kernel_rfl

private def src_wrongResolve := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){if(x!==value){$DONE('wrong value');return;}$DONE();});"
theorem wrongResolve : verdict src_wrongResolve = "failed" := by kernel_rfl

private def src_duplicate := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){assert.sameValue(x,value);}).then($DONE,$DONE);"
theorem duplicate : verdict src_duplicate = "duplicate" := by kernel_rfl

private def src_lineBreak := "var value={};var promise;try{Object.defineProperty(Array.prototype,'then',{get:function(){throw/*\n*/value;},configurable:true});promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){if(x!==value){$DONE('wrong value');return;}$DONE();});"
theorem lineBreak : verdict src_lineBreak = "unsupported" := by kernel_rfl

private def src_misnamed := "var value={};var promise;try{Object.defineProperty(Array.prototype,'then',{get:function(){throw {};},configurable:true});promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){if(x!==value){$DONE('wrong value');return;}$DONE();});"
theorem misnamed : verdict src_misnamed = "unsupported" := by kernel_rfl

private def src_wrongDelete := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem wrongDelete : verdict src_wrongDelete = "unsupported" := by kernel_rfl

private def src_noCleanup := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem noCleanup : verdict src_noCleanup = "unsupported" := by kernel_rfl

private def src_nonConfigurable := "var value={};var promise;try{Object.defineProperty(Array.prototype,'then',{get:function(){throw value;},configurable:false});promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){if(x!==value){$DONE('wrong value');return;}$DONE();});"
theorem nonConfigurable : verdict src_nonConfigurable = "unsupported" := by kernel_rfl

private def src_renamed := "var value={};var promise;try{Array.prototype.then=function(value){value(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem renamed : verdict src_renamed = "unsupported" := by kernel_rfl

private def src_wrongThen := "var value={};var promise;try{Array.prototype.then=function(r){r({});};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem wrongThen : verdict src_wrongThen = "unsupported" := by kernel_rfl

private def src_wrongMethod := "var value={};var promise;try{Array.prototype.then=function(r,reject){reject(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem wrongMethod : verdict src_wrongMethod = "unsupported" := by kernel_rfl

private def src_wrongReceiver := "var value={};var promise;try{Object.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem wrongReceiver : verdict src_wrongReceiver = "unsupported" := by kernel_rfl

private def src_emptyBody := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){},function(){$DONE('wrong');});"
theorem emptyBody : verdict src_emptyBody = "unsupported" := by kernel_rfl

private def src_shadow := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(value){if(value!==value){$DONE('bad');return;}$DONE();},function(){$DONE('wrong');});"
theorem shadow : verdict src_shadow = "unsupported" := by kernel_rfl

private def src_extraGetter := "var value={};var promise;try{Object.defineProperty(Array.prototype,'then',{get:function(){$DONE();throw value;},configurable:true});promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(){$DONE('wrong');},function(x){if(x!==value){$DONE('wrong value');return;}$DONE();});"
theorem extraGetter : verdict src_extraGetter = "unsupported" := by kernel_rfl

private def src_wrongIndex := "Object.defineProperty(Array.prototype,1,{set(){throw new Test262Error('invoked');}});Promise.allSettled([42]).then(function(){$DONE();},$DONE);"
theorem wrongIndex : verdict src_wrongIndex = "unsupported" := by kernel_rfl

private def src_wrongAttribute := "Object.defineProperty(Array.prototype,0,{get(){throw new Test262Error('invoked');}});Promise.allSettled([42]).then(function(){$DONE();},$DONE);"
theorem wrongAttribute : verdict src_wrongAttribute = "unsupported" := by kernel_rfl

private def src_nonempty := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([1]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem nonempty : verdict src_nonempty = "unsupported" := by kernel_rfl

private def src_unsupportedOp := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.any([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});"
theorem unsupportedOp : verdict src_unsupportedOp = "unsupported" := by kernel_rfl

private def src_suffix := "var value={};var promise;try{Array.prototype.then=function(r){r(value);};promise=Promise.all([]);}finally{delete Array.prototype.then;}promise.then(function(x){if(x!==value){$DONE('wrong value');return;}$DONE();},function(){$DONE('wrong');});$DONE();"
theorem suffix : verdict src_suffix = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromisePrototype.Tests

#print axioms JsProof.Test262.AsyncPromisePrototype.sentinel
#print axioms JsProof.Test262.AsyncPromisePrototype.proto
#print axioms JsProof.Test262.AsyncPromisePrototype.source
#print axioms JsProof.Test262.AsyncPromisePrototype.result
#print axioms JsProof.Test262.AsyncPromisePrototype.method
#print axioms JsProof.Test262.AsyncPromisePrototype.getter
#print axioms JsProof.Test262.AsyncPromisePrototype.setter
#print axioms JsProof.Test262.AsyncPromisePrototype.record
#print axioms JsProof.Test262.AsyncPromisePrototype.thenKey
#print axioms JsProof.Test262.AsyncPromisePrototype.zero
#print axioms JsProof.Test262.AsyncPromisePrototype.Invocation
#print axioms JsProof.Test262.AsyncPromisePrototype.Heap
#print axioms JsProof.Test262.AsyncPromisePrototype.calls
#print axioms JsProof.Test262.AsyncPromisePrototype.blank
#print axioms JsProof.Test262.AsyncPromisePrototype.initial
#print axioms JsProof.Test262.AsyncPromisePrototype.define
#print axioms JsProof.Test262.AsyncPromisePrototype.writeMethod
#print axioms JsProof.Test262.AsyncPromisePrototype.installGetter
#print axioms JsProof.Test262.AsyncPromisePrototype.installSetter
#print axioms JsProof.Test262.AsyncPromisePrototype.removeThen
#print axioms JsProof.Test262.AsyncPromisePrototype.allocate
#print axioms JsProof.Test262.AsyncPromisePrototype.get
#print axioms JsProof.Test262.AsyncPromisePrototype.slot
#print axioms JsProof.Test262.AsyncPromisePrototype.slot_frame
#print axioms JsProof.Test262.AsyncPromisePrototype.first
#print axioms JsProof.Test262.AsyncPromisePrototype.setterObject
#print axioms JsProof.Test262.AsyncPromisePrototype.protectedHeap
#print axioms JsProof.Test262.AsyncPromisePrototype.indexed
#print axioms JsProof.Test262.AsyncPromisePrototype.occupied
#print axioms JsProof.Test262.AsyncPromisePrototype.vacant
#print axioms JsProof.Test262.AsyncPromisePrototype.create_own
#print axioms JsProof.Test262.AsyncPromisePrototype.assign_calls
#print axioms JsProof.Test262.AsyncPromisePrototype.installed_survives
#print axioms JsProof.Test262.AsyncPromisePrototype.hidden
#print axioms JsProof.Test262.AsyncPromisePrototype.visible
#print axioms JsProof.Test262.AsyncPromisePrototype.configured
#print axioms JsProof.Test262.AsyncPromisePrototype.prepared
#print axioms JsProof.Test262.AsyncPromisePrototype.access
#print axioms JsProof.Test262.AsyncPromisePrototype.afterGetter
#print axioms JsProof.Test262.AsyncPromisePrototype.getter_configured
#print axioms JsProof.Test262.AsyncPromisePrototype.method_configured
#print axioms JsProof.Test262.AsyncPromisePrototype.data_read
#print axioms JsProof.Test262.AsyncPromisePrototype.inherited_exception
#print axioms JsProof.Test262.AsyncPromisePrototype.removed
#print axioms JsProof.Test262.AsyncPromisePrototype.captured
#print axioms JsProof.Test262.AsyncPromisePrototype.Pick
#print axioms JsProof.Test262.AsyncPromisePrototype.Pick.view
#print axioms JsProof.Test262.AsyncPromisePrototype.select
#print axioms JsProof.Test262.AsyncPromisePrototype.plainHeap
#print axioms JsProof.Test262.AsyncPromisePrototype.changedLog
#print axioms JsProof.Test262.AsyncPromisePrototype.read_before_delete
#print axioms JsProof.Test262.AsyncPromisePrototype.throw_before_delete
#print axioms JsProof.Test262.AsyncPromisePrototype.project
#print axioms JsProof.Test262.AsyncPromisePrototype.projected
#print axioms JsProof.Test262.AsyncPromisePrototype.dropView
#print axioms JsProof.Test262.AsyncPromisePrototype.method_capture
#print axioms JsProof.Test262.AsyncPromisePrototype.thrown_value
#print axioms JsProof.Test262.AsyncPromisePrototype.Product
#print axioms JsProof.Test262.AsyncPromisePrototype.Product.op
#print axioms JsProof.Test262.AsyncPromisePrototype.Hook
#print axioms JsProof.Test262.AsyncPromisePrototype.Pattern
#print axioms JsProof.Test262.AsyncPromisePrototype.File
#print axioms JsProof.Test262.AsyncPromisePrototype.File.links
#print axioms JsProof.Test262.AsyncPromisePrototype.Hook.install
#print axioms JsProof.Test262.AsyncPromisePrototype.Hook.expected
#print axioms JsProof.Test262.AsyncPromisePrototype.Pattern.expected
#print axioms JsProof.Test262.AsyncPromisePrototype.base
#print axioms JsProof.Test262.AsyncPromisePrototype.saved
#print axioms JsProof.Test262.AsyncPromisePrototype.Opened
#print axioms JsProof.Test262.AsyncPromisePrototype.opening
#print axioms JsProof.Test262.AsyncPromisePrototype.opening_iff
#print axioms JsProof.Test262.AsyncPromisePrototype.retained
#print axioms JsProof.Test262.AsyncPromisePrototype.immediate_rejection
#print axioms JsProof.Test262.AsyncPromisePrototype.retained_called
#print axioms JsProof.Test262.AsyncPromisePrototype.Starting
#print axioms JsProof.Test262.AsyncPromisePrototype.beginIndexed
#print axioms JsProof.Test262.AsyncPromisePrototype.statusKey
#print axioms JsProof.Test262.AsyncPromisePrototype.valueKey
#print axioms JsProof.Test262.AsyncPromisePrototype.stateText
#print axioms JsProof.Test262.AsyncPromisePrototype.fulfilled
#print axioms JsProof.Test262.AsyncPromisePrototype.record_fields
#print axioms JsProof.Test262.AsyncPromisePrototype.cell
#print axioms JsProof.Test262.AsyncPromisePrototype.prepare
#print axioms JsProof.Test262.AsyncPromisePrototype.materialize
#print axioms JsProof.Test262.AsyncPromisePrototype.singleStep
#print axioms JsProof.Test262.AsyncPromisePrototype.Ready
#print axioms JsProof.Test262.AsyncPromisePrototype.Ready.watcher
#print axioms JsProof.Test262.AsyncPromisePrototype.subscribe
#print axioms JsProof.Test262.AsyncPromisePrototype.arm
#print axioms JsProof.Test262.AsyncPromisePrototype.File.launch
#print axioms JsProof.Test262.AsyncPromisePrototype.fromInput
#print axioms JsProof.Test262.AsyncPromisePrototype.output
#print axioms JsProof.Test262.AsyncPromisePrototype.protected_output
#print axioms JsProof.Test262.AsyncPromisePrototype.input_job
#print axioms JsProof.Test262.AsyncPromisePrototype.own_output
#print axioms JsProof.Test262.AsyncPromisePrototype.stepToNotice
#print axioms JsProof.Test262.AsyncPromisePrototype.notice
#print axioms JsProof.Test262.AsyncPromisePrototype.fromQueue
#print axioms JsProof.Test262.AsyncPromisePrototype.resultingHeap
#print axioms JsProof.Test262.AsyncPromisePrototype.Arrived
#print axioms JsProof.Test262.AsyncPromisePrototype.arrival
#print axioms JsProof.Test262.AsyncPromisePrototype.Snapshot
#print axioms JsProof.Test262.AsyncPromisePrototype.File.run
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Execution
#print axioms JsProof.Test262.AsyncPromisePrototype.File.run_iff
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Execution.arrived
#print axioms JsProof.Test262.AsyncPromisePrototype.prior
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Execution.history
#print axioms JsProof.Test262.AsyncPromisePrototype.answer
#print axioms JsProof.Test262.AsyncPromisePrototype.answer_iff
#print axioms JsProof.Test262.AsyncPromisePrototype.Snapshot.complete
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Success
#print axioms JsProof.Test262.AsyncPromisePrototype.File.check
#print axioms JsProof.Test262.AsyncPromisePrototype.File.check_iff
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Post
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Execution.fixed
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Success.post
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Success.getter
#print axioms JsProof.Test262.AsyncPromisePrototype.File.Success.index
#print axioms JsProof.Test262.AsyncPromisePrototype.Tokens
#print axioms JsProof.Test262.AsyncPromisePrototype.Reader
#print axioms JsProof.Test262.AsyncPromisePrototype.lexAll
#print axioms JsProof.Test262.AsyncPromisePrototype.operation
#print axioms JsProof.Test262.AsyncPromisePrototype.thenFn
#print axioms JsProof.Test262.AsyncPromisePrototype.descriptor
#print axioms JsProof.Test262.AsyncPromisePrototype.throwing
#print axioms JsProof.Test262.AsyncPromisePrototype.readHook
#print axioms JsProof.Test262.AsyncPromisePrototype.inherited
#print axioms JsProof.Test262.AsyncPromisePrototype.readSetter
#print axioms JsProof.Test262.AsyncPromisePrototype.Role
#print axioms JsProof.Test262.AsyncPromisePrototype.role
#print axioms JsProof.Test262.AsyncPromisePrototype.paired
#print axioms JsProof.Test262.AsyncPromisePrototype.File.valid
#print axioms JsProof.Test262.AsyncPromisePrototype.readFile
#print axioms JsProof.Test262.AsyncPromisePrototype.parse
#print axioms JsProof.Test262.AsyncPromisePrototype.parse_iff
#print axioms JsProof.Test262.AsyncPromisePrototype.Pass
#print axioms JsProof.Test262.AsyncPromisePrototype.pass
#print axioms JsProof.Test262.AsyncPromisePrototype.Pass.checked
#print axioms JsProof.Test262.AsyncPromisePrototype.Pass.completed
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.resolve
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.getter
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.setter
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.fresh
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.alternative
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongThrow
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongResolve
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.duplicate
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.lineBreak
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.misnamed
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongDelete
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.noCleanup
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.nonConfigurable
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.renamed
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongThen
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongMethod
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongReceiver
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.emptyBody
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.shadow
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.extraGetter
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongIndex
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.wrongAttribute
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.nonempty
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.unsupportedOp
#print axioms JsProof.Test262.AsyncPromisePrototype.Tests.suffix
