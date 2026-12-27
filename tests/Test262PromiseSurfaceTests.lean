import Test262Reflexivity
import Test262PromiseSurface
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseSurface.Tests

private def verdict (helper : Helpers) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check helper then return "passed"
  if f.required != helper then return "mismatch"
  return "failed"

private def src_constructible := "assert.sameValue(isConstructor(Promise), true);new Promise(()=>{});"
theorem constructible : verdict .ctor src_constructible = "passed" := by kernel_rfl

private def src_constructibleFail := "assert.sameValue(isConstructor(Promise), false);new Promise(()=>{});"
theorem constructibleFail : verdict .ctor src_constructibleFail = "failed" := by kernel_rfl

private def src_ctorGate := "assert.sameValue(isConstructor(Promise), true);new Promise(()=>{});"
theorem ctorGate : verdict .plain src_ctorGate = "mismatch" := by kernel_rfl

private def src_ctorNeedCall := "assert.sameValue(isConstructor(Promise), true);"
theorem ctorNeedCall : verdict .ctor src_ctorNeedCall = "unsupported" := by kernel_rfl

private def src_ctorNewline := "assert.sameValue(isConstructor(Promise), true);new Promise(()/*\n*/=>{});"
theorem ctorNewline : verdict .ctor src_ctorNewline = "unsupported" := by kernel_rfl

private def src_ctorWrongTarget := "assert.sameValue(isConstructor(Promise), true);new Object(()=>{});"
theorem ctorWrongTarget : verdict .ctor src_ctorWrongTarget = "unsupported" := by kernel_rfl

private def src_ctorTail := "assert.sameValue(isConstructor(Promise), true);new Promise(()=>{});throw 0;"
theorem ctorTail : verdict .ctor src_ctorTail = "unsupported" := by kernel_rfl

private def src_order := "var propNames=Object.getOwnPropertyNames(Promise); var lengthIndex=propNames.indexOf(\"length\");var nameIndex=propNames.indexOf(\"name\");assert(lengthIndex>=0&&nameIndex===lengthIndex+1);"
theorem order : verdict .plain src_order = "passed" := by kernel_rfl

private def src_orderGe := "var propNames=Object.getOwnPropertyNames(Promise); var lengthIndex=propNames.indexOf(\"length\");var nameIndex=propNames.indexOf(\"name\");assert(lengthIndex> =0&&nameIndex===lengthIndex+1);"
theorem orderGe : verdict .plain src_orderGe = "unsupported" := by kernel_rfl

private def src_orderWrongStep := "var propNames=Object.getOwnPropertyNames(Promise); var lengthIndex=propNames.indexOf(\"length\");var nameIndex=propNames.indexOf(\"name\");assert(lengthIndex>=0&&nameIndex===lengthIndex+2);"
theorem orderWrongStep : verdict .plain src_orderWrongStep = "unsupported" := by kernel_rfl

private def src_orderSwap := "var propNames=Object.getOwnPropertyNames(Promise); var lengthIndex=propNames.indexOf(\"length\");var nameIndex=propNames.indexOf(\"name\");assert(lengthIndex>=0&&nameIndex===nameIndex+1);"
theorem orderSwap : verdict .plain src_orderSwap = "unsupported" := by kernel_rfl

private def src_properParent := "assert.sameValue(Object.getPrototypeOf(Promise.prototype), Object.prototype);"
theorem properParent : verdict .plain src_properParent = "passed" := by kernel_rfl

private def src_wrongParent := "assert.sameValue(Object.getPrototypeOf(Promise.prototype), Promise);"
theorem wrongParent : verdict .plain src_wrongParent = "failed" := by kernel_rfl

private def src_speciesReceiver := "assert.sameValue(Promise[Symbol.species], Promise);"
theorem speciesReceiver : verdict .plain src_speciesReceiver = "passed" := by kernel_rfl

private def src_distinctSpecies := "assert.sameValue(Promise[Symbol.species], Promise.prototype);"
theorem distinctSpecies : verdict .plain src_distinctSpecies = "failed" := by kernel_rfl

private def src_getterName := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(desc.get.name, 'get [Symbol.species]');"
theorem getterName : verdict .plain src_getterName = "passed" := by kernel_rfl

private def src_noSetter := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(desc.set, undefined);"
theorem noSetter : verdict .plain src_noSetter = "passed" := by kernel_rfl

private def src_wrongSetter := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(desc.set, null);"
theorem wrongSetter : verdict .plain src_wrongSetter = "failed" := by kernel_rfl

private def src_getterScope := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(descriptor.get.name, 'get [Symbol.species]');"
theorem getterScope : verdict .plain src_getterScope = "unsupported" := by kernel_rfl

private def src_getterNameFail := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(desc.get.name, 'species');"
theorem getterNameFail : verdict .plain src_getterNameFail = "failed" := by kernel_rfl

private def src_length := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);verifyProperty(desc.get,'length',{value:0,writable:false,enumerable:false,configurable:true,});"
theorem length : verdict .property src_length = "passed" := by kernel_rfl

private def src_negZero := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);verifyProperty(desc.get,'length',{value:-0,writable:false,enumerable:false,configurable:true,});"
theorem negZero : verdict .property src_negZero = "failed" := by kernel_rfl

private def src_lengthFailure := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);verifyProperty(desc.get,'length',{value:1,writable:false,enumerable:false,configurable:true,});"
theorem lengthFailure : verdict .property src_lengthFailure = "failed" := by kernel_rfl

private def src_writableFailure := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);verifyProperty(desc.get,'length',{value:0,writable:true,enumerable:false,configurable:true,});"
theorem writableFailure : verdict .property src_writableFailure = "failed" := by kernel_rfl

private def src_setter := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);verifyProperty(desc.set,'length',{value:0,writable:false,enumerable:false,configurable:true,});"
theorem setter : verdict .property src_setter = "unsupported" := by kernel_rfl

private def src_fieldMissing := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);verifyProperty(desc.get,'length',{value:0,writable:false,configurable:true,});"
theorem fieldMissing : verdict .property src_fieldMissing = "unsupported" := by kernel_rfl

private def src_duplicate := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);verifyProperty(desc.get,'length',{value:1,value:0,writable:false,enumerable:false,configurable:true,});"
theorem duplicate : verdict .property src_duplicate = "unsupported" := by kernel_rfl

private def src_access := "assert.sameValue(Promise[Symbol.species], Promise);verifyNotWritable(Promise,Symbol.species,Symbol.species);verifyNotEnumerable(Promise,Symbol.species);verifyConfigurable(Promise,Symbol.species);"
theorem access : verdict .property src_access = "passed" := by kernel_rfl

private def src_noWrite := "var desc=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(desc.set, undefined);verifyNotEnumerable(Promise,Symbol.species);verifyConfigurable(Promise,Symbol.species);"
theorem noWrite : verdict .property src_noWrite = "passed" := by kernel_rfl

private def src_badVerifyTarget := "assert.sameValue(Promise[Symbol.species], Promise);verifyNotWritable(Promise,Symbol.species,Symbol.toStringTag);verifyNotEnumerable(Promise,Symbol.species);verifyConfigurable(Promise,Symbol.species);"
theorem badVerifyTarget : verdict .property src_badVerifyTarget = "unsupported" := by kernel_rfl

private def src_missingDelete := "assert.sameValue(Promise[Symbol.species], Promise);verifyNotWritable(Promise,Symbol.species,Symbol.species);verifyNotEnumerable(Promise,Symbol.species);"
theorem missingDelete : verdict .property src_missingDelete = "unsupported" := by kernel_rfl

private def src_extraRead := "assert.sameValue(Promise[Symbol.species], Promise);verifyNotWritable(Promise,Symbol.species,Symbol.species);verifyNotEnumerable(Promise,Symbol.species);verifyConfigurable(Promise,Symbol.species);assert.sameValue(typeof Promise, 'function');"
theorem extraRead : verdict .property src_extraRead = "unsupported" := by kernel_rfl

private def src_thenDesc := "verifyProperty(Promise.prototype,'then',{writable:true,enumerable:false,configurable:true,});"
theorem thenDesc : verdict .property src_thenDesc = "passed" := by kernel_rfl

private def src_extraDesc := "verifyProperty(Promise.prototype,'then',{writable:true,enumerable:false,configurable:true,});verifyProperty(Promise.prototype,'then',{writable:true,enumerable:false,configurable:true,});"
theorem extraDesc : verdict .property src_extraDesc = "unsupported" := by kernel_rfl

private def src_invalidName := "verifyProperty(Promise.prototype,'rescue',{writable:true,enumerable:false,configurable:true,});"
theorem invalidName : verdict .property src_invalidName = "unsupported" := by kernel_rfl

private def src_descriptorOption := "verifyProperty(Promise.prototype,'then',{writable:true,enumerable:false,configurable:true,},{restore:true});"
theorem descriptorOption : verdict .property src_descriptorOption = "unsupported" := by kernel_rfl

private def src_tag := "verifyProperty(Promise.prototype,Symbol.toStringTag,{value:'Promise',writable:false,enumerable:false,configurable:true,})"
theorem tag : verdict .property src_tag = "passed" := by kernel_rfl

private def src_tagFailure := "verifyProperty(Promise.prototype,Symbol.toStringTag,{value:'Other',writable:false,enumerable:false,configurable:true,})"
theorem tagFailure : verdict .property src_tagFailure = "failed" := by kernel_rfl

private def src_post := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem post : verdict .property src_post = "passed" := by kernel_rfl

private def src_postExplicitSemi := "var instance=Promise.withResolvers();verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:true,});verifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,});verifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,});"
theorem postExplicitSemi : verdict .property src_postExplicitSemi = "passed" := by kernel_rfl

private def src_postWithComment := "var instance=Promise.withResolvers();verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:true,})/*\n*/verifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})/*\n*/verifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem postWithComment : verdict .property src_postWithComment = "passed" := by kernel_rfl

private def src_asiNeeded := "var instance=Promise.withResolvers();verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:true,}) verifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,}) verifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem asiNeeded : verdict .property src_asiNeeded = "unsupported" := by kernel_rfl

private def src_duplicateKey := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})"
theorem duplicateKey : verdict .property src_duplicateKey = "unsupported" := by kernel_rfl

private def src_confusedOwner := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(Promise,'promise',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem confusedOwner : verdict .property src_confusedOwner = "unsupported" := by kernel_rfl

private def src_recordOrder := "var instance=Promise.withResolvers();verifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,});verifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,});verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:true,})"
theorem recordOrder : verdict .property src_recordOrder = "unsupported" := by kernel_rfl

private def src_recordEnum := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(instance,'promise',{writable:true,enumerable:false,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem recordEnum : verdict .property src_recordEnum = "failed" := by kernel_rfl

private def src_recordConfig := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:false,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem recordConfig : verdict .property src_recordConfig = "failed" := by kernel_rfl

private def src_recordWrite := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(instance,'promise',{writable:false,enumerable:true,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem recordWrite : verdict .property src_recordWrite = "failed" := by kernel_rfl

private def src_recordValue := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(instance,'promise',{value:null,writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem recordValue : verdict .property src_recordValue = "failed" := by kernel_rfl

private def src_recordMissing := "var instance=Promise.withResolvers();verifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,});verifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem recordMissing : verdict .property src_recordMissing = "unsupported" := by kernel_rfl

private def src_helperAbsent := "var instance=Promise.withResolvers();assert(instance instanceof Object);verifyProperty(instance,'promise',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'resolve',{writable:true,enumerable:true,configurable:true,})\nverifyProperty(instance,'reject',{writable:true,enumerable:true,configurable:true,})"
theorem helperAbsent : verdict .plain src_helperAbsent = "mismatch" := by kernel_rfl

private def src_helperSurplus := "assert.sameValue(typeof Promise, 'function');"
theorem helperSurplus : verdict .property src_helperSurplus = "mismatch" := by kernel_rfl

private def src_unboundP := "assert.sameValue(p.then.length, 2);"
theorem unboundP : verdict .plain src_unboundP = "unsupported" := by kernel_rfl

private def src_mixedNames := "var p=Promise.resolve(3);assert.sameValue(instance, null);"
theorem mixedNames : verdict .plain src_mixedNames = "unsupported" := by kernel_rfl

private def src_ready := "var p=Promise.resolve(3);assert.sameValue(p.finally, Promise.prototype.finally);"
theorem ready : verdict .plain src_ready = "passed" := by kernel_rfl

private def src_pending := "var p=new Promise(function(){});assert(!!(p.then instanceof Function));assert.sameValue(p.then.length, 2);"
theorem pending : verdict .plain src_pending = "passed" := by kernel_rfl

private def src_arityWrong := "var p=Promise.resolve(3);assert.sameValue(p.then.length, 1);"
theorem arityWrong : verdict .plain src_arityWrong = "failed" := by kernel_rfl

private def src_arityFinally := "var p=Promise.resolve(3);assert.sameValue(p.finally.length, 1);"
theorem arityFinally : verdict .plain src_arityFinally = "passed" := by kernel_rfl

private def src_distinct := "var p=Promise.resolve(3);assert.notSameValue(p.then, Promise.prototype.catch);"
theorem distinct : verdict .plain src_distinct = "passed" := by kernel_rfl

private def src_sameFails := "var p=Promise.resolve(3);assert.sameValue(p.then, Promise.prototype.catch);"
theorem sameFails : verdict .plain src_sameFails = "failed" := by kernel_rfl

private def src_wrongBoolean := "assert.sameValue(Promise.prototype.catch instanceof Function, 1);"
theorem wrongBoolean : verdict .plain src_wrongBoolean = "failed" := by kernel_rfl

private def src_bypass := "assert.sameValue('function', 'function');"
theorem bypass : verdict .plain src_bypass = "unsupported" := by kernel_rfl

private def src_noTest := "var p=Promise.resolve(3);"
theorem noTest : verdict .plain src_noTest = "unsupported" := by kernel_rfl

private def src_shadow := "var Promise=Object;assert.sameValue(typeof Promise, 'function');"
theorem shadow : verdict .plain src_shadow = "unsupported" := by kernel_rfl

private def src_secondVar := "var p=Promise.resolve(3);var p=Promise.resolve(3);assert.sameValue(typeof Promise, 'function');"
theorem secondVar : verdict .plain src_secondVar = "unsupported" := by kernel_rfl

private def src_unsupportedChain := "var p=Promise.resolve(3);p.then(()=>{});assert.sameValue(typeof Promise, 'function');"
theorem unsupportedChain : verdict .plain src_unsupportedChain = "unsupported" := by kernel_rfl

private def src_trailing := "var p=Promise.resolve(3);assert.sameValue(p.finally, Promise.prototype.finally);p=0;"
theorem trailing : verdict .plain src_trailing = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseSurface.Tests

#print axioms JsProof.Test262.PromiseSurface.Helpers
#print axioms JsProof.Test262.PromiseSurface.V
#print axioms JsProof.Test262.PromiseSurface.World
#print axioms JsProof.Test262.PromiseSurface.Tokens
#print axioms JsProof.Test262.PromiseSurface.Reader
#print axioms JsProof.Test262.PromiseSurface.lexAll
#print axioms JsProof.Test262.PromiseSurface.Method
#print axioms JsProof.Test262.PromiseSurface.Method.name
#print axioms JsProof.Test262.PromiseSurface.Method.arity
#print axioms JsProof.Test262.PromiseSurface.Setup
#print axioms JsProof.Test262.PromiseSurface.Expr
#print axioms JsProof.Test262.PromiseSurface.Check
#print axioms JsProof.Test262.PromiseSurface.Spec
#print axioms JsProof.Test262.PromiseSurface.Owner
#print axioms JsProof.Test262.PromiseSurface.Probe
#print axioms JsProof.Test262.PromiseSurface.File
#print axioms JsProof.Test262.PromiseSurface.File.required
#print axioms JsProof.Test262.PromiseSurface.File.hasTest
#print axioms JsProof.Test262.PromiseSurface.speciesKey
#print axioms JsProof.Test262.PromiseSurface.fieldName
#print axioms JsProof.Test262.PromiseSurface.ctor
#print axioms JsProof.Test262.PromiseSurface.proto
#print axioms JsProof.Test262.PromiseSurface.getter
#print axioms JsProof.Test262.PromiseSurface.Method.id
#print axioms JsProof.Test262.PromiseSurface.objectCtor
#print axioms JsProof.Test262.PromiseSurface.factory
#print axioms JsProof.Test262.PromiseSurface.speciesDescriptor
#print axioms JsProof.Test262.PromiseSurface.constructorObject
#print axioms JsProof.Test262.PromiseSurface.methodSlot
#print axioms JsProof.Test262.PromiseSurface.prototypeObject
#print axioms JsProof.Test262.PromiseSurface.methodObject
#print axioms JsProof.Test262.PromiseSurface.initial
#print axioms JsProof.Test262.PromiseSurface.names
#print axioms JsProof.Test262.PromiseSurface.relative_order
#print axioms JsProof.Test262.PromiseSurface.constructor_layout
#print axioms JsProof.Test262.PromiseSurface.getter_layout
#print axioms JsProof.Test262.PromiseSurface.method_layout
#print axioms JsProof.Test262.PromiseSurface.Pending
#print axioms JsProof.Test262.PromiseSurface.allocate
#print axioms JsProof.Test262.PromiseSurface.Pending.record
#print axioms JsProof.Test262.PromiseSurface.Pending.publish
#print axioms JsProof.Test262.PromiseSurface.Memory
#print axioms JsProof.Test262.PromiseSurface.separate
#print axioms JsProof.Test262.PromiseSurface.record_own
#print axioms JsProof.Test262.PromiseSurface.published_function
#print axioms JsProof.Test262.PromiseSurface.Pending.call
#print axioms JsProof.Test262.PromiseSurface.channel
#print axioms JsProof.Test262.PromiseSurface.shared_once
#print axioms JsProof.Test262.PromiseSurface.access
#print axioms JsProof.Test262.PromiseSurface.get
#print axioms JsProof.Test262.PromiseSurface.own
#print axioms JsProof.Test262.PromiseSurface.accessor
#print axioms JsProof.Test262.PromiseSurface.helperTrial
#print axioms JsProof.Test262.PromiseSurface.Start
#print axioms JsProof.Test262.PromiseSurface.Pending.start
#print axioms JsProof.Test262.PromiseSurface.Pending.bundle
#print axioms JsProof.Test262.PromiseSurface.Setup.begin
#print axioms JsProof.Test262.PromiseSurface.Expr.read
#print axioms JsProof.Test262.PromiseSurface.Check.holds
#print axioms JsProof.Test262.PromiseSurface.get_species
#print axioms JsProof.Test262.PromiseSurface.helper_constructs
#print axioms JsProof.Test262.PromiseSurface.constructed_pending
#print axioms JsProof.Test262.PromiseSurface.method_inherited
#print axioms JsProof.Test262.PromiseSurface.Spec.matches
#print axioms JsProof.Test262.PromiseSurface.visible
#print axioms JsProof.Test262.PromiseSurface.data
#print axioms JsProof.Test262.PromiseSurface.forbidden
#print axioms JsProof.Test262.PromiseSurface.species
#print axioms JsProof.Test262.PromiseSurface.Owner.id
#print axioms JsProof.Test262.PromiseSurface.Probe.run
#print axioms JsProof.Test262.PromiseSurface.Local
#print axioms JsProof.Test262.PromiseSurface.Local.still
#print axioms JsProof.Test262.PromiseSurface.Local.update
#print axioms JsProof.Test262.PromiseSurface.Local.remove
#print axioms JsProof.Test262.PromiseSurface.Local.trans
#print axioms JsProof.Test262.PromiseSurface.restored_data
#print axioms JsProof.Test262.PromiseSurface.Removed
#print axioms JsProof.Test262.PromiseSurface.removed
#print axioms JsProof.Test262.PromiseSurface.listed
#print axioms JsProof.Test262.PromiseSurface.Verified
#print axioms JsProof.Test262.PromiseSurface.data_effect
#print axioms JsProof.Test262.PromiseSurface.trial
#print axioms JsProof.Test262.PromiseSurface.thenSome
#print axioms JsProof.Test262.PromiseSurface.reject_species_write
#print axioms JsProof.Test262.PromiseSurface.AccessorEffect
#print axioms JsProof.Test262.PromiseSurface.species_effect
#print axioms JsProof.Test262.PromiseSurface.Effect
#print axioms JsProof.Test262.PromiseSurface.observed
#print axioms JsProof.Test262.PromiseSurface.run
#print axioms JsProof.Test262.PromiseSurface.Steps
#print axioms JsProof.Test262.PromiseSurface.Steps.complete
#print axioms JsProof.Test262.PromiseSurface.steps_iff
#print axioms JsProof.Test262.PromiseSurface.slot
#print axioms JsProof.Test262.PromiseSurface.Probe.address
#print axioms JsProof.Test262.PromiseSurface.Probe.atKey
#print axioms JsProof.Test262.PromiseSurface.removal_effect
#print axioms JsProof.Test262.PromiseSurface.Effect.single
#print axioms JsProof.Test262.PromiseSurface.Effect.changed
#print axioms JsProof.Test262.PromiseSurface.Steps.lookup
#print axioms JsProof.Test262.PromiseSurface.Steps.present
#print axioms JsProof.Test262.PromiseSurface.no_repeat
#print axioms JsProof.Test262.PromiseSurface.Answer
#print axioms JsProof.Test262.PromiseSurface.Answer.final
#print axioms JsProof.Test262.PromiseSurface.File.accepts
#print axioms JsProof.Test262.PromiseSurface.File.run
#print axioms JsProof.Test262.PromiseSurface.File.check
#print axioms JsProof.Test262.PromiseSurface.File.Execution
#print axioms JsProof.Test262.PromiseSurface.File.run_iff
#print axioms JsProof.Test262.PromiseSurface.File.check_iff
#print axioms JsProof.Test262.PromiseSurface.File.Execution.unique
#print axioms JsProof.Test262.PromiseSurface.every
#print axioms JsProof.Test262.PromiseSurface.empty
#print axioms JsProof.Test262.PromiseSurface.File.Post
#print axioms JsProof.Test262.PromiseSurface.File.Execution.post
#print axioms JsProof.Test262.PromiseSurface.resultChecks
#print axioms JsProof.Test262.PromiseSurface.published_clean
#print axioms JsProof.Test262.PromiseSurface.untouched_saved_callbacks
#print axioms JsProof.Test262.PromiseSurface.Read.Scope
#print axioms JsProof.Test262.PromiseSurface.Read.prelude
#print axioms JsProof.Test262.PromiseSurface.Read.method
#print axioms JsProof.Test262.PromiseSurface.Read.bool
#print axioms JsProof.Test262.PromiseSurface.Read.construct
#print axioms JsProof.Test262.PromiseSurface.Read.order
#print axioms JsProof.Test262.PromiseSurface.Read.spec
#print axioms JsProof.Test262.PromiseSurface.Read.terminator
#print axioms JsProof.Test262.PromiseSurface.Read.readSpec
#print axioms JsProof.Test262.PromiseSurface.Read.record
#print axioms JsProof.Test262.PromiseSurface.Read.species
#print axioms JsProof.Test262.PromiseSurface.Read.prototype
#print axioms JsProof.Test262.PromiseSurface.Read.probes
#print axioms JsProof.Test262.PromiseSurface.Read.intrinsic
#print axioms JsProof.Test262.PromiseSurface.Read.localValue
#print axioms JsProof.Test262.PromiseSurface.Read.value
#print axioms JsProof.Test262.PromiseSurface.Read.instanceOf
#print axioms JsProof.Test262.PromiseSurface.Read.term
#print axioms JsProof.Test262.PromiseSurface.Read.assertion
#print axioms JsProof.Test262.PromiseSurface.Read.assertions
#print axioms JsProof.Test262.PromiseSurface.ordinary
#print axioms JsProof.Test262.PromiseSurface.parse
#print axioms JsProof.Test262.PromiseSurface.Pass
#print axioms JsProof.Test262.PromiseSurface.pass
#print axioms JsProof.Test262.PromiseSurface.Pass.checked
#print axioms JsProof.Test262.PromiseSurface.Pass.completed
#print axioms JsProof.Test262.PromiseSurface.Tests.constructible
#print axioms JsProof.Test262.PromiseSurface.Tests.constructibleFail
#print axioms JsProof.Test262.PromiseSurface.Tests.ctorGate
#print axioms JsProof.Test262.PromiseSurface.Tests.ctorNeedCall
#print axioms JsProof.Test262.PromiseSurface.Tests.ctorNewline
#print axioms JsProof.Test262.PromiseSurface.Tests.ctorWrongTarget
#print axioms JsProof.Test262.PromiseSurface.Tests.ctorTail
#print axioms JsProof.Test262.PromiseSurface.Tests.order
#print axioms JsProof.Test262.PromiseSurface.Tests.orderGe
#print axioms JsProof.Test262.PromiseSurface.Tests.orderWrongStep
#print axioms JsProof.Test262.PromiseSurface.Tests.orderSwap
#print axioms JsProof.Test262.PromiseSurface.Tests.properParent
#print axioms JsProof.Test262.PromiseSurface.Tests.wrongParent
#print axioms JsProof.Test262.PromiseSurface.Tests.speciesReceiver
#print axioms JsProof.Test262.PromiseSurface.Tests.distinctSpecies
#print axioms JsProof.Test262.PromiseSurface.Tests.getterName
#print axioms JsProof.Test262.PromiseSurface.Tests.noSetter
#print axioms JsProof.Test262.PromiseSurface.Tests.wrongSetter
#print axioms JsProof.Test262.PromiseSurface.Tests.getterScope
#print axioms JsProof.Test262.PromiseSurface.Tests.getterNameFail
#print axioms JsProof.Test262.PromiseSurface.Tests.length
#print axioms JsProof.Test262.PromiseSurface.Tests.negZero
#print axioms JsProof.Test262.PromiseSurface.Tests.lengthFailure
#print axioms JsProof.Test262.PromiseSurface.Tests.writableFailure
#print axioms JsProof.Test262.PromiseSurface.Tests.setter
#print axioms JsProof.Test262.PromiseSurface.Tests.fieldMissing
#print axioms JsProof.Test262.PromiseSurface.Tests.duplicate
#print axioms JsProof.Test262.PromiseSurface.Tests.access
#print axioms JsProof.Test262.PromiseSurface.Tests.noWrite
#print axioms JsProof.Test262.PromiseSurface.Tests.badVerifyTarget
#print axioms JsProof.Test262.PromiseSurface.Tests.missingDelete
#print axioms JsProof.Test262.PromiseSurface.Tests.extraRead
#print axioms JsProof.Test262.PromiseSurface.Tests.thenDesc
#print axioms JsProof.Test262.PromiseSurface.Tests.extraDesc
#print axioms JsProof.Test262.PromiseSurface.Tests.invalidName
#print axioms JsProof.Test262.PromiseSurface.Tests.descriptorOption
#print axioms JsProof.Test262.PromiseSurface.Tests.tag
#print axioms JsProof.Test262.PromiseSurface.Tests.tagFailure
#print axioms JsProof.Test262.PromiseSurface.Tests.post
#print axioms JsProof.Test262.PromiseSurface.Tests.postExplicitSemi
#print axioms JsProof.Test262.PromiseSurface.Tests.postWithComment
#print axioms JsProof.Test262.PromiseSurface.Tests.asiNeeded
#print axioms JsProof.Test262.PromiseSurface.Tests.duplicateKey
#print axioms JsProof.Test262.PromiseSurface.Tests.confusedOwner
#print axioms JsProof.Test262.PromiseSurface.Tests.recordOrder
#print axioms JsProof.Test262.PromiseSurface.Tests.recordEnum
#print axioms JsProof.Test262.PromiseSurface.Tests.recordConfig
#print axioms JsProof.Test262.PromiseSurface.Tests.recordWrite
#print axioms JsProof.Test262.PromiseSurface.Tests.recordValue
#print axioms JsProof.Test262.PromiseSurface.Tests.recordMissing
#print axioms JsProof.Test262.PromiseSurface.Tests.helperAbsent
#print axioms JsProof.Test262.PromiseSurface.Tests.helperSurplus
#print axioms JsProof.Test262.PromiseSurface.Tests.unboundP
#print axioms JsProof.Test262.PromiseSurface.Tests.mixedNames
#print axioms JsProof.Test262.PromiseSurface.Tests.ready
#print axioms JsProof.Test262.PromiseSurface.Tests.pending
#print axioms JsProof.Test262.PromiseSurface.Tests.arityWrong
#print axioms JsProof.Test262.PromiseSurface.Tests.arityFinally
#print axioms JsProof.Test262.PromiseSurface.Tests.distinct
#print axioms JsProof.Test262.PromiseSurface.Tests.sameFails
#print axioms JsProof.Test262.PromiseSurface.Tests.wrongBoolean
#print axioms JsProof.Test262.PromiseSurface.Tests.bypass
#print axioms JsProof.Test262.PromiseSurface.Tests.noTest
#print axioms JsProof.Test262.PromiseSurface.Tests.shadow
#print axioms JsProof.Test262.PromiseSurface.Tests.secondVar
#print axioms JsProof.Test262.PromiseSurface.Tests.unsupportedChain
#print axioms JsProof.Test262.PromiseSurface.Tests.trailing
