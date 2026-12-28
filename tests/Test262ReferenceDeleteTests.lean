import Test262ReferenceDelete
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferenceDelete.Tests

def test (s : String) (sloppy := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => if sloppy then single p else check p

def compare (declared outcome post : String) :=
  "if(typeof(__ref)!=='undefined'){throw new Test262Error('P'+(typeof(__ref)));};" ++
  "var obj=new Object();" ++ declared ++ "__ref=obj;" ++
  "if(typeof(__ref)==='undefined'){throw new Test262Error('Q');};" ++
  "if(delete __ref!==" ++ outcome ++ "){throw new Test262Error('R'+(delete __ref));};" ++
  "if(typeof(__ref)!=='" ++ post ++ "'){throw new Test262Error('S'+(typeof(__ref)));};" ++
  "if(typeof(obj)!=='object'){throw new Test262Error('T'+(typeof(obj)));};"

theorem locked : test (compare "var " "false" "object") true = true := by kernel_rfl

theorem loose : test (compare "" "true" "undefined") true = true := by kernel_rfl

theorem retained : test (compare "" "true" "object") true = false := by kernel_rfl

theorem direct : test ("this.y=1;if((delete this.y)!==true){" ++
    "throw new Test262Error('a'+((delete this.y)));};" ++
    "if(this.y!==undefined){throw new Test262Error('b'+(this.y));}") = true := by kernel_rfl

theorem masked : test (compare "var " "true" "undefined") true = false := by kernel_rfl

theorem early : test (compare "" "true" "undefined") = false := by kernel_rfl

theorem extra : test (compare "" "true" "undefined" ++ "obj=0;") true = false := by kernel_rfl

theorem stored : test ("var y=1;var result=delete y;if(result){" ++
    "throw new Test262Error('a'+result);};" ++
    "if(y!==1){throw new Test262Error('b'+(y));}") true = true := by kernel_rfl

end JsProof.Test262.ReferenceDelete.Tests

#print axioms JsProof.Test262.ReferenceDelete.Heap
#print axioms JsProof.Test262.ReferenceDelete.global
#print axioms JsProof.Test262.ReferenceDelete.ordinary
#print axioms JsProof.Test262.ReferenceDelete.objectProto
#print axioms JsProof.Test262.ReferenceDelete.start
#print axioms JsProof.Test262.ReferenceDelete.context
#print axioms JsProof.Test262.ReferenceDelete.read
#print axioms JsProof.Test262.ReferenceDelete.fetch
#print axioms JsProof.Test262.ReferenceDelete.actions
#print axioms JsProof.Test262.ReferenceDelete.put
#print axioms JsProof.Test262.ReferenceDelete.constant
#print axioms JsProof.Test262.ReferenceDelete.construct
#print axioms JsProof.Test262.ReferenceDelete.inspected
#print axioms JsProof.Test262.ReferenceDelete.remove
#print axioms JsProof.Test262.ReferenceDelete.removal
#print axioms JsProof.Test262.ReferenceDelete.y
#print axioms JsProof.Test262.ReferenceDelete.createY
#print axioms JsProof.Test262.ReferenceDelete.deleteY
#print axioms JsProof.Test262.ReferenceDelete.getY
#print axioms JsProof.Test262.ReferenceDelete.own
#print axioms JsProof.Test262.ReferenceDelete.declared
#print axioms JsProof.Test262.ReferenceDelete.inserted
#print axioms JsProof.Test262.ReferenceDelete.chosen
#print axioms JsProof.Test262.ReferenceDelete.absent
#print axioms JsProof.Test262.ReferenceDelete.strictName
#print axioms JsProof.Test262.ReferenceDelete.Form
#print axioms JsProof.Test262.ReferenceDelete.Form.names
#print axioms JsProof.Test262.ReferenceDelete.Form.sloppy
#print axioms JsProof.Test262.ReferenceDelete.Report
#print axioms JsProof.Test262.ReferenceDelete.undef
#print axioms JsProof.Test262.ReferenceDelete.object
#print axioms JsProof.Test262.ReferenceDelete.direct
#print axioms JsProof.Test262.ReferenceDelete.declaration
#print axioms JsProof.Test262.ReferenceDelete.aliases
#print axioms JsProof.Test262.ReferenceDelete.execute
#print axioms JsProof.Test262.ReferenceDelete.cell
#print axioms JsProof.Test262.ReferenceDelete.state
#print axioms JsProof.Test262.ReferenceDelete.saved
#print axioms JsProof.Test262.ReferenceDelete.created
#print axioms JsProof.Test262.ReferenceDelete.aliased
#print axioms JsProof.Test262.ReferenceDelete.expected
#print axioms JsProof.Test262.ReferenceDelete.performed
#print axioms JsProof.Test262.ReferenceDelete.invalid
#print axioms JsProof.Test262.ReferenceDelete.preBinding
#print axioms JsProof.Test262.ReferenceDelete.suffix
#print axioms JsProof.Test262.ReferenceDelete.unchangedObject
#print axioms JsProof.Test262.ReferenceDelete.Tokens
#print axioms JsProof.Test262.ReferenceDelete.lex
#print axioms JsProof.Test262.ReferenceDelete.Program
#print axioms JsProof.Test262.ReferenceDelete.Read.diagnostic
#print axioms JsProof.Test262.ReferenceDelete.Read.semi
#print axioms JsProof.Test262.ReferenceDelete.Read.direct
#print axioms JsProof.Test262.ReferenceDelete.Read.declareVar
#print axioms JsProof.Test262.ReferenceDelete.Read.typeTest
#print axioms JsProof.Test262.ReferenceDelete.Read.failType
#print axioms JsProof.Test262.ReferenceDelete.Read.binding
#print axioms JsProof.Test262.ReferenceDelete.Read.aliases
#print axioms JsProof.Test262.ReferenceDelete.Read.script
#print axioms JsProof.Test262.ReferenceDelete.parse
#print axioms JsProof.Test262.ReferenceDelete.parse_iff
#print axioms JsProof.Test262.ReferenceDelete.valid
#print axioms JsProof.Test262.ReferenceDelete.succeeds
#print axioms JsProof.Test262.ReferenceDelete.check
#print axioms JsProof.Test262.ReferenceDelete.single
#print axioms JsProof.Test262.ReferenceDelete.Passed
#print axioms JsProof.Test262.ReferenceDelete.succeeds_iff
#print axioms JsProof.Test262.ReferenceDelete.alias_only
#print axioms JsProof.Test262.ReferenceDelete.Pass
#print axioms JsProof.Test262.ReferenceDelete.pass
#print axioms JsProof.Test262.ReferenceDelete.pass_both
#print axioms JsProof.Test262.ReferenceDelete.pass_sloppy
#print axioms JsProof.Test262.ReferenceDelete.replay
#print axioms JsProof.Test262.ReferenceDelete.Tests.locked
#print axioms JsProof.Test262.ReferenceDelete.Tests.loose
#print axioms JsProof.Test262.ReferenceDelete.Tests.retained
#print axioms JsProof.Test262.ReferenceDelete.Tests.direct
#print axioms JsProof.Test262.ReferenceDelete.Tests.masked
#print axioms JsProof.Test262.ReferenceDelete.Tests.early
#print axioms JsProof.Test262.ReferenceDelete.Tests.extra
#print axioms JsProof.Test262.ReferenceDelete.Tests.stored
