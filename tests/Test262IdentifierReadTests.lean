import Test262IdentifierRead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.IdentifierRead.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}this.y++;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = some true := by kernel_rfl
example : inspect "try{this.z;z;throw new Test262Error(\"bad\"+(z));}catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error(\"bad\"+(e));}}" = some true := by kernel_rfl
example : inspect "if(this.x!==true){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}this.y++;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = some false := by kernel_rfl
example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==false){throw new Test262Error(\"bad\"+(object.prop));}this.y++;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = some false := by kernel_rfl
example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}this.y++;if(isNaN(y)!==false){throw new Test262Error(\"bad\"+(y));}" = some false := by kernel_rfl
example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}this.y\n++;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = none := by kernel_rfl
example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}++this.y;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = none := by kernel_rfl
example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}y++;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = none := by kernel_rfl
example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}let object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}this.y++;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = none := by kernel_rfl
example : inspect "if(this.x!==undefined){throw new Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}this.y++;if(Number.isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = none := by kernel_rfl
example : inspect "if(this.x!==undefined){throw\nnew Test262Error(\"bad\"+(this.x));}var object=new Object();if(object.prop!==undefined){throw new Test262Error(\"bad\"+(object.prop));}this.y++;if(isNaN(y)!==true){throw new Test262Error(\"bad\"+(y));}" = none := by kernel_rfl
example : inspect "try{this.z;z;throw new Test262Error(\"bad\"+(z));}catch(e){if((e instanceof ReferenceError)!==false){throw new Test262Error(\"bad\"+(e));}}" = some false := by kernel_rfl
example : inspect "try{this.z;z;throw new Test262Error(\"bad\"+(z));}catch(e){if((e instanceof TypeError)!==true){throw new Test262Error(\"bad\"+(e));}}" = none := by kernel_rfl
example : inspect "try{this.z;throw new Test262Error(\"bad\"+(z));}catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error(\"bad\"+(e));}}" = none := by kernel_rfl
example : inspect "try{z;this.z;throw new Test262Error(\"bad\"+(z));}catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error(\"bad\"+(e));}}" = none := by kernel_rfl
example : inspect "try{this.z;z;throw new Test262Error(\"bad\"+(z));}catch(z){if((e instanceof ReferenceError)!==true){throw new Test262Error(\"bad\"+(e));}}" = none := by kernel_rfl
example : inspect "try{this.z;z;throw new Test262Error(\"bad\"+(z));}catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error(\"bad\"+(e));}}z;" = none := by kernel_rfl

end JsProof.Test262.IdentifierRead.Tests

#print axioms JsProof.Test262.IdentifierRead.V
#print axioms JsProof.Test262.IdentifierRead.Missing
#print axioms JsProof.Test262.IdentifierRead.missing
#print axioms JsProof.Test262.IdentifierRead.global
#print axioms JsProof.Test262.IdentifierRead.fresh
#print axioms JsProof.Test262.IdentifierRead.y
#print axioms JsProof.Test262.IdentifierRead.receiver
#print axioms JsProof.Test262.IdentifierRead.start
#print axioms JsProof.Test262.IdentifierRead.unfilled
#print axioms JsProof.Test262.IdentifierRead.declared
#print axioms JsProof.Test262.IdentifierRead.built
#print axioms JsProof.Test262.IdentifierRead.filled
#print axioms JsProof.Test262.IdentifierRead.placed
#print axioms JsProof.Test262.IdentifierRead.after
#print axioms JsProof.Test262.IdentifierRead.realm
#print axioms JsProof.Test262.IdentifierRead.context
#print axioms JsProof.Test262.IdentifierRead.lookup
#print axioms JsProof.Test262.IdentifierRead.Constructed
#print axioms JsProof.Test262.IdentifierRead.constructed
#print axioms JsProof.Test262.IdentifierRead.actions
#print axioms JsProof.Test262.IdentifierRead.Created
#print axioms JsProof.Test262.IdentifierRead.created
#print axioms JsProof.Test262.IdentifierRead.proto
#print axioms JsProof.Test262.IdentifierRead.ctor
#print axioms JsProof.Test262.IdentifierRead.name
#print axioms JsProof.Test262.IdentifierRead.refCtor
#print axioms JsProof.Test262.IdentifierRead.errCtor
#print axioms JsProof.Test262.IdentifierRead.intrinsics
#print axioms JsProof.Test262.IdentifierRead.createdError
#print axioms JsProof.Test262.IdentifierRead.errorValue
#print axioms JsProof.Test262.IdentifierRead.thrown
#print axioms JsProof.Test262.IdentifierRead.world
#print axioms JsProof.Test262.IdentifierRead.ref
#print axioms JsProof.Test262.IdentifierRead.root
#print axioms JsProof.Test262.IdentifierRead.bare
#print axioms JsProof.Test262.IdentifierRead.body
#print axioms JsProof.Test262.IdentifierRead.Caught
#print axioms JsProof.Test262.IdentifierRead.caught
#print axioms JsProof.Test262.IdentifierRead.lex
#print axioms JsProof.Test262.IdentifierRead.Expected
#print axioms JsProof.Test262.IdentifierRead.Expected.value
#print axioms JsProof.Test262.IdentifierRead.Program
#print axioms JsProof.Test262.IdentifierRead.same
#print axioms JsProof.Test262.IdentifierRead.yes
#print axioms JsProof.Test262.IdentifierRead.approved
#print axioms JsProof.Test262.IdentifierRead.Observed
#print axioms JsProof.Test262.IdentifierRead.equality
#print axioms JsProof.Test262.IdentifierRead.evaluated
#print axioms JsProof.Test262.IdentifierRead.diagnostic
#print axioms JsProof.Test262.IdentifierRead.expected
#print axioms JsProof.Test262.IdentifierRead.condition
#print axioms JsProof.Test262.IdentifierRead.member
#print axioms JsProof.Test262.IdentifierRead.abrupt
#print axioms JsProof.Test262.IdentifierRead.parse
#print axioms JsProof.Test262.IdentifierRead.Pass
#print axioms JsProof.Test262.IdentifierRead.verified
#print axioms JsProof.Test262.IdentifierRead.Pass.replay
