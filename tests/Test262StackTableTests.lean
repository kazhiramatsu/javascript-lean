import Test262StackTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackTable.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var errors=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];errors.push([Ctor.name,makeNativeError(Ctor,true)]);}for(var i=0;i<errors.length;++i){var name=errors[i][0];var err=errors[i][1];assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,name+'?');var result=set.call(err,'A'+name);assert.sameValue(result,undefined,name+'B');verifyProperty(err,'stack',{value:'A'+name,writable:true,enumerable:true,configurable:true,});}var plain={};set.call(plain,'c');verifyProperty(plain,'stack',{value:'c',writable:true,enumerable:true,configurable:true,});" = some true := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];if(Ctor===Error) continue;prototypes.push([Ctor.name+'.prototype',Ctor.prototype]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][1];assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');set.call(proto,'B'+label);verifyProperty(proto,'stack',{value:'B'+label,writable:true,enumerable:true,configurable:true,});assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');}" = some true := by kernel_rfl
example : inspect false "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];if(Ctor===Error) continue;prototypes.push([Ctor.name+'.prototype',Ctor.prototype]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][1];assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');set.call(proto,'B'+label);verifyProperty(proto,'stack',{value:'B'+label,writable:true,enumerable:true,configurable:true,});assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');}" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var errors=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];errors.push([Ctor.name,makeNativeError(Ctor,false)]);}for(var i=0;i<errors.length;++i){var name=errors[i][0];var err=errors[i][1];assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,name+'?');var result=set.call(err,'A'+name);assert.sameValue(result,undefined,name+'B');verifyProperty(err,'stack',{value:'A'+name,writable:true,enumerable:true,configurable:true,});}var plain={};set.call(plain,'c');verifyProperty(plain,'stack',{value:'c',writable:true,enumerable:true,configurable:true,});" = none := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var errors=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];errors.push([Ctor.name,makeNativeError(Ctor,true)]);}for(var i=0;i<errors.length;++i){var name=errors[i][0];var err=errors[i][1];assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,name+'?');var result=set.call(err,'A'+name);assert.sameValue(result,undefined,name+'B');verifyProperty(err,'stack',{value:'C'+name,writable:true,enumerable:true,configurable:true,});}var plain={};set.call(plain,'c');verifyProperty(plain,'stack',{value:'c',writable:true,enumerable:true,configurable:true,});" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];if(Ctor===TypeError) continue;prototypes.push([Ctor.name+'.prototype',Ctor.prototype]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][1];assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');set.call(proto,'B'+label);verifyProperty(proto,'stack',{value:'B'+label,writable:true,enumerable:true,configurable:true,});assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');}" = none := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];if(Ctor===Error) continue;prototypes.push([Ctor.name+'.prototype',Ctor.prototype]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][0];assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');set.call(proto,'B'+label);verifyProperty(proto,'stack',{value:'B'+label,writable:true,enumerable:true,configurable:true,});assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');}" = none := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];if(Ctor===Error) continue;prototypes.push([Ctor.name+'.prototype',Ctor.prototype]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][1];assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');set.call(proto,'B'+label);verifyProperty(proto,'stack',{value:'B'+label,writable:true,enumerable:true,configurable:false,});assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');}" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];if(Ctor===Error) continue;prototypes.push([Ctor.name+'.prototype',Ctor.prototype]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][1];assert.sameValue(Object.getOwnPropertyDescriptor(proto,'stack'),undefined,label+'a');set.call(proto,'B'+label);verifyProperty(proto,'stack',{value:'B'+label,writable:true,enumerable:true,configurable:true,});}" = none := by kernel_rfl

end JsProof.Test262.StackTable.Tests

#print axioms JsProof.Test262.StackTable.K
#print axioms JsProof.Test262.StackTable.Row
#print axioms JsProof.Test262.StackTable.Row.slots
#print axioms JsProof.Test262.StackTable.Row.array
#print axioms JsProof.Test262.StackTable.Row.Indexed
#print axioms JsProof.Test262.StackTable.index
#print axioms JsProof.Test262.StackTable.metadata
#print axioms JsProof.Test262.StackTable.prototype
#print axioms JsProof.Test262.StackTable.combine
#print axioms JsProof.Test262.StackTable.Agrees
#print axioms JsProof.Test262.StackTable.agrees
#print axioms JsProof.Test262.StackTable.Verified
#print axioms JsProof.Test262.StackTable.verify
#print axioms JsProof.Test262.StackTable.Visits
#print axioms JsProof.Test262.StackTable.Table
#print axioms JsProof.Test262.StackTable.Table.length
#print axioms JsProof.Test262.StackTable.Table.after
#print axioms JsProof.Test262.StackTable.Table.fresh
#print axioms JsProof.Test262.StackTable.Table.ordered
#print axioms JsProof.Test262.StackTable.table
#print axioms JsProof.Test262.StackTable.parent
#print axioms JsProof.Test262.StackTable.instanceRow
#print axioms JsProof.Test262.StackTable.Table.visited
#print axioms JsProof.Test262.StackTable.Instances
#print axioms JsProof.Test262.StackTable.instances
#print axioms JsProof.Test262.StackTable.first
#print axioms JsProof.Test262.StackTable.next
#print axioms JsProof.Test262.StackTable.different
#print axioms JsProof.Test262.StackTable.inherited
#print axioms JsProof.Test262.StackTable.Select
#print axioms JsProof.Test262.StackTable.selected
#print axioms JsProof.Test262.StackTable.selects
#print axioms JsProof.Test262.StackTable.toRow
#print axioms JsProof.Test262.StackTable.Select.visits
#print axioms JsProof.Test262.StackTable.Prototypes
#print axioms JsProof.Test262.StackTable.prototypes
#print axioms JsProof.Test262.StackTable.Program
#print axioms JsProof.Test262.StackTable.approved
#print axioms JsProof.Test262.StackTable.Observed
#print axioms JsProof.Test262.StackTable.approved_iff
#print axioms JsProof.Test262.StackTable.lex
#print axioms JsProof.Test262.StackTable.label
#print axioms JsProof.Test262.StackTable.receiver
#print axioms JsProof.Test262.StackTable.verifiedSpec
#print axioms JsProof.Test262.StackTable.absent
#print axioms JsProof.Test262.StackTable.prototypeRead
#print axioms JsProof.Test262.StackTable.instanceRead
#print axioms JsProof.Test262.StackTable.parse
#print axioms JsProof.Test262.StackTable.Pass
#print axioms JsProof.Test262.StackTable.verified
#print axioms JsProof.Test262.StackTable.Pass.replay
