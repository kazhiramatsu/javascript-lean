import Test262StackAccess
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackAccess.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
open JsProof.Objects
example (render : Render) : getStack render start (.object home) = (.normal .undef,start) := by rfl
example (s : Text) : setStack unused start home (.object home) (ErrorRender.text s) = some (.typeError,start) :=
  refuses_home _ _ _ _
example (call : Calls (List ObjectId)) (v : V) :
    setStack call start home v (.primitive (.flag true)) = some (.typeError,start) :=
  no_coercion _ _ (fun _ h => by cases h) _

example : inspect .get "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(typeof get,'function');var badReceivers=[['u',undefined],['n',null],['t',true],['f',false],['o',1],['s','sample'],typeof Symbol==='undefined'?null:['y',Symbol('s')],typeof BigInt==='undefined'?null:['B',BigInt(0)]];for(var i=0;i<badReceivers.length;++i){if(!badReceivers[i])continue;var label=badReceivers[i][0];var value=badReceivers[i][1]; assert.throws(TypeError,function(){get.call(value);},label);}" = some true := by kernel_rfl
example : inspect .set "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.sameValue(typeof set,'function');var badReceivers=[['u',undefined],['n',null],['t',true],['f',false],['o',1],['s','sample'],typeof Symbol==='undefined'?null:['y',Symbol('s')],typeof BigInt==='undefined'?null:['B',BigInt(0)]];for(var i=0;i<badReceivers.length;++i){if(!badReceivers[i])continue;var label=badReceivers[i][0];var value=badReceivers[i][1]; assert.throws(TypeError,function(){set.call(value,'abc');},label);}assert.throws(TypeError,function(){set.call(undefined,0);},'u');assert.throws(TypeError,function(){set.call(null,{});},'n');" = some true := by kernel_rfl
example : inspect .getCtor "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(isConstructor(get),false,\"ctor\");assert.throws(TypeError,function(){new get();});" = some true := by kernel_rfl
example : inspect .setCtor "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.sameValue(isConstructor(set),false,\"ctor\");assert.throws(TypeError,function(){new set('');});" = some true := by kernel_rfl
example : inspect .set "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.throws(TypeError,function(){set.call(Error.prototype,'alpha');},'a');assert.throws(TypeError,function(){Error.prototype.stack='beta';},'b');var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,'d');assert.sameValue(typeof desc.get,'function','g');assert.sameValue(typeof desc.set,'function','s');assert.sameValue(desc.value,undefined,'v');assert.sameValue(desc.writable,undefined,'w');" = some true := by kernel_rfl
example : inspect .get "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(isConstructor(get),false,\"ctor\");assert.throws(TypeError,function(){new get();});" = some false := by kernel_rfl
example : inspect .getCtor "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.sameValue(isConstructor(set),false,\"ctor\");assert.throws(TypeError,function(){new set('');});" = some false := by kernel_rfl
example : inspect .get "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(typeof get,'function');var badReceivers=[['u',undefined],['n',null],['t',true],['f',false],['o',1],['s','sample'],typeof Symbol==='undefined'?null:['y',Symbol('s')],typeof BigInt==='undefined'?null:['B',BigInt(0)]];for(var i=0;i<badReceivers.length;++i){if(!badReceivers[i])continue;var label=badReceivers[i][0];var value=badReceivers[i][0]; assert.throws(TypeError,function(){get.call(value);},label);}" = none := by kernel_rfl
example : inspect .set "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.sameValue(typeof set,'object');var badReceivers=[['u',undefined],['n',null],['t',true],['f',false],['o',1],['s','sample'],typeof Symbol==='undefined'?null:['y',Symbol('s')],typeof BigInt==='undefined'?null:['B',BigInt(0)]];for(var i=0;i<badReceivers.length;++i){if(!badReceivers[i])continue;var label=badReceivers[i][0];var value=badReceivers[i][1]; assert.throws(TypeError,function(){set.call(value,'abc');},label);}assert.throws(TypeError,function(){set.call(undefined,0);},'u');assert.throws(TypeError,function(){set.call(null,{});},'n');" = some false := by kernel_rfl
example : inspect .set "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.sameValue(typeof set,'function');var badReceivers=[['u',undefined],['n',null],['t',true],['f',false],['o',1],['s','sample'],typeof Symbol==='undefined'?null:['y',Symbol('s')],typeof BigInt==='undefined'?null:['B',BigInt(0)]];for(var i=0;i<badReceivers.length;++i){if(!badReceivers[i])continue;var label=badReceivers[i][0];var value=badReceivers[i][1]; assert.throws(TypeError,function(){set.call(value,'abc');},label);}assert.throws(TypeError,function(){set.call(undefined,0);},'u');assert.throws(TypeError,function(){set.call({},null);},'n');" = none := by kernel_rfl
example : inspect .set "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.throws(TypeError,function(){set.call(Error.prototype,'alpha');},'a');assert.throws(TypeError,function(){Error.prototype.stack='beta';},'b');var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,'d');assert.sameValue(typeof desc.get,'function','g');assert.sameValue(typeof desc.set,'function','s');assert.sameValue(desc.value,undefined,'v');assert.sameValue(desc.configurable,undefined,'w');" = none := by kernel_rfl
example : inspect .setCtor "var set=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").set;assert.sameValue(isConstructor(set),true,\"ctor\");assert.throws(TypeError,function(){new set('');});" = some false := by kernel_rfl
example : inspect .getCtor "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(isConstructor(get),false,\"ctor\");assert.throws(TypeError,function(){new set();});" = none := by kernel_rfl
example : inspect .getCtor "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(isConstructor(get),false,\"ctor\");assert.throws(TypeError,function(){new get();});removed();" = none := by kernel_rfl

end JsProof.Test262.StackAccess.Tests

#print axioms JsProof.Test262.StackAccess.V
#print axioms JsProof.Test262.StackAccess.Store
#print axioms JsProof.Test262.StackAccess.Render
#print axioms JsProof.Test262.StackAccess.key
#print axioms JsProof.Test262.StackAccess.getStack
#print axioms JsProof.Test262.StackAccess.get_primitive
#print axioms JsProof.Test262.StackAccess.branded
#print axioms JsProof.Test262.StackAccess.unmarked
#print axioms JsProof.Test262.StackAccess.setStack
#print axioms JsProof.Test262.StackAccess.set_primitive
#print axioms JsProof.Test262.StackAccess.no_coercion
#print axioms JsProof.Test262.StackAccess.refuses_home
#print axioms JsProof.Test262.StackAccess.child
#print axioms JsProof.Test262.StackAccess.installed
#print axioms JsProof.Test262.StackAccess.locked
#print axioms JsProof.Test262.StackAccess.Role
#print axioms JsProof.Test262.StackAccess.Role.word
#print axioms JsProof.Test262.StackAccess.Role.label
#print axioms JsProof.Test262.StackAccess.Role.length
#print axioms JsProof.Test262.StackAccess.Realm
#print axioms JsProof.Test262.StackAccess.Realm.whereFrom
#print axioms JsProof.Test262.StackAccess.Realm.home
#print axioms JsProof.Test262.StackAccess.Realm.base
#print axioms JsProof.Test262.StackAccess.Realm.fn
#print axioms JsProof.Test262.StackAccess.Realm.body
#print axioms JsProof.Test262.StackAccess.Realm.desc
#print axioms JsProof.Test262.StackAccess.Realm.prototype
#print axioms JsProof.Test262.StackAccess.Realm.add
#print axioms JsProof.Test262.StackAccess.start
#print axioms JsProof.Test262.StackAccess.home
#print axioms JsProof.Test262.StackAccess.getter
#print axioms JsProof.Test262.StackAccess.setter
#print axioms JsProof.Test262.StackAccess.Linked
#print axioms JsProof.Test262.StackAccess.linked
#print axioms JsProof.Test262.StackAccess.distinct
#print axioms JsProof.Test262.StackAccess.label
#print axioms JsProof.Test262.StackAccess.runCall
#print axioms JsProof.Test262.StackAccess.unused
#print axioms JsProof.Test262.StackAccess.callbacks
#print axioms JsProof.Test262.StackAccess.home_get
#print axioms JsProof.Test262.StackAccess.home_set
#print axioms JsProof.Test262.StackAccess.foreign_set
#print axioms JsProof.Test262.StackAccess.Mode
#print axioms JsProof.Test262.StackAccess.Role.mode
#print axioms JsProof.Test262.StackAccess.Role.constructMode
#print axioms JsProof.Test262.StackAccess.roleTag
#print axioms JsProof.Test262.StackAccess.Visible
#print axioms JsProof.Test262.StackAccess.visible
#print axioms JsProof.Test262.StackAccess.RejectedCtor
#print axioms JsProof.Test262.StackAccess.constructor_iff
#print axioms JsProof.Test262.StackAccess.receivers
#print axioms JsProof.Test262.StackAccess.primitives
#print axioms JsProof.Test262.StackAccess.invoke
#print axioms JsProof.Test262.StackAccess.invoke_bad
#print axioms JsProof.Test262.StackAccess.Loop
#print axioms JsProof.Test262.StackAccess.Loop.count
#print axioms JsProof.Test262.StackAccess.sweep
#print axioms JsProof.Test262.StackAccess.Extra
#print axioms JsProof.Test262.StackAccess.extra
#print axioms JsProof.Test262.StackAccess.Protected
#print axioms JsProof.Test262.StackAccess.protected_home
#print axioms JsProof.Test262.StackAccess.Program
#print axioms JsProof.Test262.StackAccess.approved
#print axioms JsProof.Test262.StackAccess.Observed
#print axioms JsProof.Test262.StackAccess.approved_iff
#print axioms JsProof.Test262.StackAccess.read
#print axioms JsProof.Test262.StackAccess.scan
#print axioms JsProof.Test262.StackAccess.lex
#print axioms JsProof.Test262.StackAccess.proto
#print axioms JsProof.Test262.StackAccess.descriptor
#print axioms JsProof.Test262.StackAccess.bind
#print axioms JsProof.Test262.StackAccess.accessorHead
#print axioms JsProof.Test262.StackAccess.same
#print axioms JsProof.Test262.StackAccess.throws
#print axioms JsProof.Test262.StackAccess.caught
#print axioms JsProof.Test262.StackAccess.tagged
#print axioms JsProof.Test262.StackAccess.ctor
#print axioms JsProof.Test262.StackAccess.row
#print axioms JsProof.Test262.StackAccess.feature
#print axioms JsProof.Test262.StackAccess.entries
#print axioms JsProof.Test262.StackAccess.loopHead
#print axioms JsProof.Test262.StackAccess.readPair
#print axioms JsProof.Test262.StackAccess.callHead
#print axioms JsProof.Test262.StackAccess.extraCalls
#print axioms JsProof.Test262.StackAccess.bad
#print axioms JsProof.Test262.StackAccess.descTag
#print axioms JsProof.Test262.StackAccess.absent
#print axioms JsProof.Test262.StackAccess.protectedRead
#print axioms JsProof.Test262.StackAccess.parse
#print axioms JsProof.Test262.StackAccess.Pass
#print axioms JsProof.Test262.StackAccess.verified
#print axioms JsProof.Test262.StackAccess.Pass.replay
