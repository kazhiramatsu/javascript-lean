import Test262ErrorPrototype
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErrorPrototype.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "assert(Error.hasOwnProperty('prototype'),'test');" = some true := by kernel_rfl
example : inspect false "assert(Error.hasOwnProperty('prototype'),'test');assert(!Error.propertyIsEnumerable('prototype'),'hidden');var cout=0; for(var p in Error){if(p==='prototype'){cout++;}} assert.sameValue(cout,0,'zero');" = some true := by kernel_rfl
example : inspect false "assert(Object.prototype.isPrototypeOf(Error.prototype),'parent');" = some true := by kernel_rfl
example : inspect false "assert.throws(TypeError,()=>{Error.prototype();throw new Test262Error();});" = some true := by kernel_rfl
example : inspect false "Error.prototype.toString=Object.prototype.toString;var __tostr=Error.prototype.toString(); assert.sameValue(__tostr,\"[object Object]\",\"tag\");" = some true := by kernel_rfl
example : inspect false "var constr=Error.prototype.constructor;var err=new constr;assert.notSameValue(err,undefined,\"ok\");assert.sameValue(err.constructor,Error,\"yes\");assert(Error.prototype.isPrototypeOf(err),\"child\");Error.prototype.toString=Object.prototype.toString;assert.sameValue(err.toString(),'[object Error]','a');assert.sameValue(err.valueOf().toString(),'[object Error]','b');" = some true := by kernel_rfl
example : inspect true "assert(Error.hasOwnProperty(\"prototype\"));var __obj=Error.prototype; verifyNotWritable(Error,'prototype',null,function(){return \"unread\";});assert.sameValue(Error.prototype,__obj);" = some true := by kernel_rfl
example : inspect true "var proto=Error.prototype; verifyNotConfigurable(Error,'prototype'); try{assert.sameValue(delete Error.prototype,false);}catch(e){if(e instanceof Test262Error){throw e;}assert(e instanceof TypeError);}if(Error.prototype!==proto){throw new Test262Error(\"bad\"+Error.prototype);}" = some true := by kernel_rfl
example : inspect false "assert(Error.hasOwnProperty('prototype'),'test');assert(!Error.propertyIsEnumerable('prototype'),'hidden');var cout=0; for(var p in Error){if(p==='prototype'){cout++;}} assert.sameValue(cout,1,'zero');" = some false := by kernel_rfl
example : inspect false "assert(Error.hasOwnProperty('prototype'),'test');assert(!Error.propertyIsEnumerable('prototype'),'hidden');var cout=0; for(var p in Error){if(p==='prototype'){cout\n++;}} assert.sameValue(cout,0,'zero');" = none := by kernel_rfl
example : inspect false "Error.prototype.toString=Object.prototype.toString;var __tostr=Error.prototype.toString(); assert.sameValue(__tostr,\"[object Error]\",\"tag\");" = some false := by kernel_rfl
example : inspect false "var constr=Error.prototype.constructor;var err=new constr;assert.notSameValue(err,undefined,\"ok\");assert.sameValue(err.constructor,Error,\"yes\");assert(Error.prototype.isPrototypeOf(err),\"child\");Error.prototype.toString=Object.prototype.toString;assert.sameValue(err.toString(),'[object Object]','a');assert.sameValue(err.valueOf().toString(),'[object Error]','b');" = some false := by kernel_rfl
example : inspect false "var constr=Error.prototype.constructor;var err=new constr;assert.notSameValue(err,undefined,\"ok\");assert.sameValue(err.constructor,Error,\"yes\");assert(Error.prototype.isPrototypeOf(err),\"child\");Error.prototype.toString=Object.prototype.toString;assert.sameValue(err.toString(),'[object Error]','a');assert.sameValue(err.valueOf().toString(),'[object Error]','b');x;" = none := by kernel_rfl
example : inspect false "var proto=Error.prototype; verifyNotConfigurable(Error,'prototype'); try{assert.sameValue(delete Error.prototype,false);}catch(e){if(e instanceof Test262Error){throw e;}assert(e instanceof TypeError);}if(Error.prototype!==proto){throw new Test262Error(\"bad\"+Error.prototype);}" = some false := by kernel_rfl
example : inspect true "assert(Error.hasOwnProperty('prototype'),'test');" = some false := by kernel_rfl
example : inspect true "var proto=Error.prototype; verifyNotConfigurable(Error,'prototype'); try{assert.sameValue(delete Error.prototype,true);}catch(e){if(e instanceof Test262Error){throw e;}assert(e instanceof TypeError);}if(Error.prototype!==proto){throw new Test262Error(\"bad\"+Error.prototype);}" = some false := by kernel_rfl
example : inspect true "var proto=Error.prototype; verifyNotConfigurable(Error,'prototype'); try{assert.sameValue(delete Error.prototype,false);}catch(e){if(e instanceof Test262Error){throw\ne;}assert(e instanceof TypeError);}if(Error.prototype!==proto){throw new Test262Error(\"bad\"+Error.prototype);}" = none := by kernel_rfl
example : inspect true "assert(Error.hasOwnProperty(\"prototype\"));var __obj=Error.prototype; verifyNotWritable(Error,'prototype',null,function(){return\n\"unread\";});assert.sameValue(Error.prototype,__obj);" = none := by kernel_rfl
example : inspect false "assert.throws(TypeError,()\n=>{Error.prototype();throw new Test262Error();});" = none := by kernel_rfl
example : inspect false "assert.throws(TypeError,()=>{Error();throw new Test262Error();});" = none := by kernel_rfl

end JsProof.Test262.ErrorPrototype.Tests

#print axioms JsProof.Test262.ErrorPrototype.V
#print axioms JsProof.Test262.ErrorPrototype.prototype
#print axioms JsProof.Test262.ErrorPrototype.Fixed
#print axioms JsProof.Test262.ErrorPrototype.fixed
#print axioms JsProof.Test262.ErrorPrototype.Fixed.get
#print axioms JsProof.Test262.ErrorPrototype.Fixed.refuses
#print axioms JsProof.Test262.ErrorPrototype.Fixed.keeps
#print axioms JsProof.Test262.ErrorPrototype.Fixed.hidden
#print axioms JsProof.Test262.ErrorPrototype.count
#print axioms JsProof.Test262.ErrorPrototype.absent_count
#print axioms JsProof.Test262.ErrorPrototype.Fixed.zero
#print axioms JsProof.Test262.ErrorPrototype.enumClaim
#print axioms JsProof.Test262.ErrorPrototype.enumerated
#print axioms JsProof.Test262.ErrorPrototype.enum_zero
#print axioms JsProof.Test262.ErrorPrototype.Store
#print axioms JsProof.Test262.ErrorPrototype.Roles
#print axioms JsProof.Test262.ErrorPrototype.key
#print axioms JsProof.Test262.ErrorPrototype.root
#print axioms JsProof.Test262.ErrorPrototype.proto
#print axioms JsProof.Test262.ErrorPrototype.base
#print axioms JsProof.Test262.ErrorPrototype.replaced
#print axioms JsProof.Test262.ErrorPrototype.instanceHeap
#print axioms JsProof.Test262.ErrorPrototype.update
#print axioms JsProof.Test262.ErrorPrototype.modified
#print axioms JsProof.Test262.ErrorPrototype.dispatch
#print axioms JsProof.Test262.ErrorPrototype.no_call
#print axioms JsProof.Test262.ErrorPrototype.ObjectTag
#print axioms JsProof.Test262.ErrorPrototype.tag_object
#print axioms JsProof.Test262.ErrorPrototype.tag_object_iff
#print axioms JsProof.Test262.ErrorPrototype.Constructor
#print axioms JsProof.Test262.ErrorPrototype.instance_tag
#print axioms JsProof.Test262.ErrorPrototype.constructor_iff
#print axioms JsProof.Test262.ErrorPrototype.Program
#print axioms JsProof.Test262.ErrorPrototype.Program.helper
#print axioms JsProof.Test262.ErrorPrototype.h
#print axioms JsProof.Test262.ErrorPrototype.ctor
#print axioms JsProof.Test262.ErrorPrototype.protoId
#print axioms JsProof.Test262.ErrorPrototype.Deleted
#print axioms JsProof.Test262.ErrorPrototype.delete_iff
#print axioms JsProof.Test262.ErrorPrototype.Assigned
#print axioms JsProof.Test262.ErrorPrototype.Evidence
#print axioms JsProof.Test262.ErrorPrototype.passes
#print axioms JsProof.Test262.ErrorPrototype.complete
#print axioms JsProof.Test262.ErrorPrototype.approved
#print axioms JsProof.Test262.ErrorPrototype.Observed
#print axioms JsProof.Test262.ErrorPrototype.approved_iff
#print axioms JsProof.Test262.ErrorPrototype.lex
#print axioms JsProof.Test262.ErrorPrototype.chain
#print axioms JsProof.Test262.ErrorPrototype.equal
#print axioms JsProof.Test262.ErrorPrototype.member
#print axioms JsProof.Test262.ErrorPrototype.test
#print axioms JsProof.Test262.ErrorPrototype.invoke
#print axioms JsProof.Test262.ErrorPrototype.objectProto
#print axioms JsProof.Test262.ErrorPrototype.swap
#print axioms JsProof.Test262.ErrorPrototype.remove
#print axioms JsProof.Test262.ErrorPrototype.assign
#print axioms JsProof.Test262.ErrorPrototype.own
#print axioms JsProof.Test262.ErrorPrototype.parent
#print axioms JsProof.Test262.ErrorPrototype.refuse
#print axioms JsProof.Test262.ErrorPrototype.objectTag
#print axioms JsProof.Test262.ErrorPrototype.ctorTag
#print axioms JsProof.Test262.ErrorPrototype.parse
#print axioms JsProof.Test262.ErrorPrototype.Pass
#print axioms JsProof.Test262.ErrorPrototype.verified
#print axioms JsProof.Test262.ErrorPrototype.Pass.replay
#print axioms JsProof.Test262.ErrorPrototype.Pass.strict_delete
