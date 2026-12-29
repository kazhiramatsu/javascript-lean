import Test262ErrorCause
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErrorCause.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect true "for(var i=0;i<nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var cause={message:\"detail\"};var error=new nativeError(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new nativeError(message),\"cause\",undefined);verifyProperty(new nativeError(message,{cause:undefined}),\"cause\",{value:undefined});verifyProperty(new nativeError(message,{}),\"cause\",undefined);}" = some true := by kernel_rfl
example : inspect true "for(var i=0;i<nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var error=new nativeError(message);verifyEqualTo(error,'message',message);verifyNotEnumerable(error,'message');verifyWritable(error,'message');verifyConfigurable(error,'message');}" = some true := by kernel_rfl
example : inspect false "var message='prefix';var cause={message:\"detail\"};var error=new Error(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new Error(message),\"cause\",undefined);verifyProperty(new Error(message,{cause:undefined}),\"cause\",{value:undefined});" = some true := by kernel_rfl
example : inspect false "var errors=[];var message='prefix';var cause={message:\"detail\"};var error=new AggregateError(errors,message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new AggregateError(errors,message),\"cause\",undefined);verifyProperty(new AggregateError(errors,message,{cause:undefined}),\"cause\",{value:undefined});" = some true := by kernel_rfl
example : inspect false "var message='prefix';var error=new Error(message);verifyEqualTo(error,'message',message);verifyProperty(error,'message',{writable:true,enumerable:false,configurable:true});" = some true := by kernel_rfl
example : inspect false "for(var i=0;i<nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var cause={message:\"detail\"};var error=new nativeError(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new nativeError(message),\"cause\",undefined);verifyProperty(new nativeError(message,{cause:undefined}),\"cause\",{value:undefined});verifyProperty(new nativeError(message,{}),\"cause\",undefined);}" = some false := by kernel_rfl
example : inspect true "var message='prefix';var error=new Error(message);verifyEqualTo(error,'message',message);verifyProperty(error,'message',{writable:true,enumerable:false,configurable:true});" = some false := by kernel_rfl
example : inspect false "var message='prefix';var cause={message:\"detail\"};var error=new Error(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:false,value:cause,});verifyProperty(new Error(message),\"cause\",undefined);verifyProperty(new Error(message,{cause:undefined}),\"cause\",{value:undefined});" = some false := by kernel_rfl
example : inspect false "var message='prefix';var error=new Error(message);verifyEqualTo(error,'message',message);verifyProperty(error,'message',{writable:true,enumerable:false,configurable:false});" = some false := by kernel_rfl
example : inspect true "for(var i=0;i<nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var cause={message:\"detail\"};var error=new nativeError(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:true,writable:true,value:cause,});verifyProperty(new nativeError(message),\"cause\",undefined);verifyProperty(new nativeError(message,{cause:undefined}),\"cause\",{value:undefined});verifyProperty(new nativeError(message,{}),\"cause\",undefined);}" = some false := by kernel_rfl
example : inspect false "var message='prefix';var cause={message:\"detail\"};var error=new Error(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:error,});verifyProperty(new Error(message),\"cause\",undefined);verifyProperty(new Error(message,{cause:undefined}),\"cause\",{value:undefined});" = none := by kernel_rfl
example : inspect false "var errors=[{}];var message='prefix';var cause={message:\"detail\"};var error=new AggregateError(errors,message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new AggregateError(errors,message),\"cause\",undefined);verifyProperty(new AggregateError(errors,message,{cause:undefined}),\"cause\",{value:undefined});" = none := by kernel_rfl
example : inspect true "for(var i=0;i<nativeErrors.length;i++){var nativeError=nativeErrors[i];var message='prefix';var error=new nativeError(message);verifyEqualTo(error,'message',message);verifyNotEnumerable(error,'message');verifyWritable(error,'message');verifyConfigurable(error,'message');}" = none := by kernel_rfl
example : inspect true "for(var i=0;i<=nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var cause={message:\"detail\"};var error=new nativeError(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new nativeError(message),\"cause\",undefined);verifyProperty(new nativeError(message,{cause:undefined}),\"cause\",{value:undefined});verifyProperty(new nativeError(message,{}),\"cause\",undefined);}" = none := by kernel_rfl
example : inspect true "for(var i=0;i<nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var cause={message:\"detail\"};var error=new nativeError(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new nativeError(message),\"cause\",undefined);verifyProperty(new nativeError(message,{}),\"cause\",{value:undefined});verifyProperty(new nativeError(message,{}),\"cause\",undefined);}" = none := by kernel_rfl
example : inspect true "for(var i=0;i<nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var error=new nativeError(message);verifyEqualTo(error,'message',message);verifyNotEnumerable(error,'message');verifyNotWritable(error,'message');verifyConfigurable(error,'message');}" = none := by kernel_rfl
example : inspect true "for(var i=0;i<nativeErrors.length;++i){var nativeError=nativeErrors[i];var message='prefix';var cause={message:\"detail\"};var error=new nativeError(message,{cause});verifyProperty(error,\"cause\",{configurable:true,enumerable:false,writable:true,value:cause,});verifyProperty(new nativeError(message),\"cause\",undefined);verifyProperty(new nativeError(message,{cause:undefined}),\"cause\",{value:undefined});verifyProperty(new nativeError(message,{}),\"cause\",undefined);" = none := by kernel_rfl
example : inspect false "var message='prefix';var error=new Error(message);verifyEqualTo(error,'message',message);verifyProperty(error,'message',{writable:true,enumerable:false,configurable:true});x;" = none := by kernel_rfl
example : inspect false "var message='unlikelyValue';var error=new Error(message);verifyEqualTo(error,'message',message);verifyProperty(error,'message',{writable:true,enumerable:false,configurable:true});" = some true := by kernel_rfl

end JsProof.Test262.ErrorCause.Tests

#print axioms JsProof.Test262.ErrorCause.V
#print axioms JsProof.Test262.ErrorCause.causeKey
#print axioms JsProof.Test262.ErrorCause.hidden
#print axioms JsProof.Test262.ErrorCause.define
#print axioms JsProof.Test262.ErrorCause.Defined
#print axioms JsProof.Test262.ErrorCause.define_iff
#print axioms JsProof.Test262.ErrorCause.Defined.result
#print axioms JsProof.Test262.ErrorCause.Access
#print axioms JsProof.Test262.ErrorCause.ordinary
#print axioms JsProof.Test262.ErrorCause.inspect
#print axioms JsProof.Test262.ErrorCause.install
#print axioms JsProof.Test262.ErrorCause.Inspected
#print axioms JsProof.Test262.ErrorCause.Installed
#print axioms JsProof.Test262.ErrorCause.install_iff
#print axioms JsProof.Test262.ErrorCause.has_abrupt
#print axioms JsProof.Test262.ErrorCause.no_get
#print axioms JsProof.Test262.ErrorCause.get_abrupt
#print axioms JsProof.Test262.ErrorCause.present
#print axioms JsProof.Test262.ErrorCause.trial
#print axioms JsProof.Test262.ErrorCause.distinct
#print axioms JsProof.Test262.ErrorCause.Changed
#print axioms JsProof.Test262.ErrorCause.Changed.refl
#print axioms JsProof.Test262.ErrorCause.Changed.trans
#print axioms JsProof.Test262.ErrorCause.changed
#print axioms JsProof.Test262.ErrorCause.Invisible
#print axioms JsProof.Test262.ErrorCause.hidden_invisible
#print axioms JsProof.Test262.ErrorCause.Probe
#print axioms JsProof.Test262.ErrorCause.probe
#print axioms JsProof.Test262.ErrorCause.Store
#print axioms JsProof.Test262.ErrorCause.Extension
#print axioms JsProof.Test262.ErrorCause.Extension.refl
#print axioms JsProof.Test262.ErrorCause.Extension.trans
#print axioms JsProof.Test262.ErrorCause.Extension.add
#print axioms JsProof.Test262.ErrorCause.Extension.edit
#print axioms JsProof.Test262.ErrorCause.after_edit
#print axioms JsProof.Test262.ErrorCause.plain
#print axioms JsProof.Test262.ErrorCause.optionObject
#print axioms JsProof.Test262.ErrorCause.messageObject
#print axioms JsProof.Test262.ErrorCause.Choice
#print axioms JsProof.Test262.ErrorCause.Choice.prepare
#print axioms JsProof.Test262.ErrorCause.Choice.value
#print axioms JsProof.Test262.ErrorCause.Choice.result
#print axioms JsProof.Test262.ErrorCause.Input
#print axioms JsProof.Test262.ErrorCause.Choice.prepared
#print axioms JsProof.Test262.ErrorCause.Input.keep
#print axioms JsProof.Test262.ErrorCause.Choice.apply
#print axioms JsProof.Test262.ErrorCause.Input.applied
#print axioms JsProof.Test262.ErrorCause.errorsKey
#print axioms JsProof.Test262.ErrorCause.emptyInput
#print axioms JsProof.Test262.ErrorCause.sourceArray
#print axioms JsProof.Test262.ErrorCause.Supplied
#print axioms JsProof.Test262.ErrorCause.supplied_next
#print axioms JsProof.Test262.ErrorCause.Finish
#print axioms JsProof.Test262.ErrorCause.Stable
#print axioms JsProof.Test262.ErrorCause.finish
#print axioms JsProof.Test262.ErrorCause.messageValue
#print axioms JsProof.Test262.ErrorCause.Permitted
#print axioms JsProof.Test262.ErrorCause.addMessage
#print axioms JsProof.Test262.ErrorCause.message
#print axioms JsProof.Test262.ErrorCause.fields
#print axioms JsProof.Test262.ErrorCause.Built
#print axioms JsProof.Test262.ErrorCause.Made
#print axioms JsProof.Test262.ErrorCause.make
#print axioms JsProof.Test262.ErrorCause.causeObject
#print axioms JsProof.Test262.ErrorCause.Operation
#print axioms JsProof.Test262.ErrorCause.Operation.input
#print axioms JsProof.Test262.ErrorCause.Operation.choice
#print axioms JsProof.Test262.ErrorCause.Operation.prepared
#print axioms JsProof.Test262.ErrorCause.Operation.verified
#print axioms JsProof.Test262.ErrorCause.Task
#print axioms JsProof.Test262.ErrorCause.Task.Step
#print axioms JsProof.Test262.ErrorCause.probe_at
#print axioms JsProof.Test262.ErrorCause.Operation.read
#print axioms JsProof.Test262.ErrorCause.Task.step
#print axioms JsProof.Test262.ErrorCause.Sequence
#print axioms JsProof.Test262.ErrorCause.run
#print axioms JsProof.Test262.ErrorCause.Group
#print axioms JsProof.Test262.ErrorCause.Group.nativeLoop
#print axioms JsProof.Test262.ErrorCause.Group.targets
#print axioms JsProof.Test262.ErrorCause.Attributes
#print axioms JsProof.Test262.ErrorCause.Attributes.valid
#print axioms JsProof.Test262.ErrorCause.Attributes.matches
#print axioms JsProof.Test262.ErrorCause.matches_iff
#print axioms JsProof.Test262.ErrorCause.Program
#print axioms JsProof.Test262.ErrorCause.Program.operations
#print axioms JsProof.Test262.ErrorCause.Program.jobs
#print axioms JsProof.Test262.ErrorCause.base
#print axioms JsProof.Test262.ErrorCause.initial
#print axioms JsProof.Test262.ErrorCause.available
#print axioms JsProof.Test262.ErrorCause.CanStart
#print axioms JsProof.Test262.ErrorCause.batch
#print axioms JsProof.Test262.ErrorCause.combine
#print axioms JsProof.Test262.ErrorCause.plan
#print axioms JsProof.Test262.ErrorCause.length
#print axioms JsProof.Test262.ErrorCause.native_count
#print axioms JsProof.Test262.ErrorCause.admissible
#print axioms JsProof.Test262.ErrorCause.approved
#print axioms JsProof.Test262.ErrorCause.Observed
#print axioms JsProof.Test262.ErrorCause.admissible_message
#print axioms JsProof.Test262.ErrorCause.approved_iff
#print axioms JsProof.Test262.ErrorCause.read
#print axioms JsProof.Test262.ErrorCause.scan
#print axioms JsProof.Test262.ErrorCause.lex
#print axioms JsProof.Test262.ErrorCause.key
#print axioms JsProof.Test262.ErrorCause.loop
#print axioms JsProof.Test262.ErrorCause.Group.call
#print axioms JsProof.Test262.ErrorCause.bind
#print axioms JsProof.Test262.ErrorCause.verify
#print axioms JsProof.Test262.ErrorCause.flags
#print axioms JsProof.Test262.ErrorCause.omitted
#print axioms JsProof.Test262.ErrorCause.explicitUndef
#print axioms JsProof.Test262.ErrorCause.causeBody
#print axioms JsProof.Test262.ErrorCause.nativeCheck
#print axioms JsProof.Test262.ErrorCause.messageBody
#print axioms JsProof.Test262.ErrorCause.readBody
#print axioms JsProof.Test262.ErrorCause.parse
#print axioms JsProof.Test262.ErrorCause.Pass
#print axioms JsProof.Test262.ErrorCause.verified
#print axioms JsProof.Test262.ErrorCause.Pass.replay
#print axioms JsProof.Test262.ErrorCause.Pass.native_iterations
