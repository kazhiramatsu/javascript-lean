import Test262UsingOf
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.UsingOf.Tests

def verify (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => (parse ts).any bothModes
  | .error _ => false

def client (last actual : String) :=
  "var using,of=[[4],[5],[6]],result=[];for(using of of [8,7," ++ last ++
  "]){result.push(using);}assert.sameValue(result.length,1);assert.sameValue(result[0]," ++
  actual ++ ");"

theorem comma : verify (client "1" "5") = true := by kernel_rfl

theorem invalid : verify (client "1" "6") = false := by kernel_rfl

theorem crossed : verify (client "3" "6") = false := by kernel_rfl

theorem awaited : verify "async function f(){for(await using of of []){}}" = true := by kernel_rfl

theorem intervening :
    verify "async function f(){for(await using/*\r\n*/of of []){}}" = false := by kernel_rfl

theorem sync :
    verify "for(using x=null;;)break;for(using of=null;;)break;" = true := by kernel_rfl

theorem localOne : verify "{using x=null;}" = true := by kernel_rfl

theorem pair : verify "{using x=null,y=null;}" = true := by kernel_rfl

theorem repeated : verify "{using x=null,x=null;}" = false := by kernel_rfl

theorem line : verify "{using\nx=null;}" = false := by kernel_rfl

theorem script :
    verify "async function f(){await using x=null,y=null;}f();" = false := by kernel_rfl

theorem readOnly : check false (.dormant .declarations) = true := by kernel_rfl

theorem directive :
    (action true (.dormant .forOf)).map (fun r => r.value.asValue) =
      some (.text (GeneratorMeta.ascii "use strict")) := by kernel_rfl

end JsProof.Test262.UsingOf.Tests

#print axioms JsProof.Test262.UsingOf.Body
#print axioms JsProof.Test262.UsingOf.prior
#print axioms JsProof.Test262.UsingOf.declare
#print axioms JsProof.Test262.UsingOf.declaration
#print axioms JsProof.Test262.UsingOf.if_invoked
#print axioms JsProof.Test262.UsingOf.binding
#print axioms JsProof.Test262.UsingOf.block
#print axioms JsProof.Test262.UsingOf.inBlock
#print axioms JsProof.Test262.UsingOf.local_only
#print axioms JsProof.Test262.UsingOf.block_clean
#print axioms JsProof.Test262.UsingOf.immediate
#print axioms JsProof.Test262.UsingOf.abrupt_clean
#print axioms JsProof.Test262.UsingOf.both
#print axioms JsProof.Test262.UsingOf.both_clean
#print axioms JsProof.Test262.UsingOf.Source
#print axioms JsProof.Test262.UsingOf.row
#print axioms JsProof.Test262.UsingOf.matrix
#print axioms JsProof.Test262.UsingOf.inert
#print axioms JsProof.Test262.UsingOf.comma
#print axioms JsProof.Test262.UsingOf.select
#print axioms JsProof.Test262.UsingOf.selected
#print axioms JsProof.Test262.UsingOf.reaches
#print axioms JsProof.Test262.UsingOf.pushed
#print axioms JsProof.Test262.UsingOf.push
#print axioms JsProof.Test262.UsingOf.inserted
#print axioms JsProof.Test262.UsingOf.Trace
#print axioms JsProof.Test262.UsingOf.runOne
#print axioms JsProof.Test262.UsingOf.assignment
#print axioms JsProof.Test262.UsingOf.singleton
#print axioms JsProof.Test262.UsingOf.comma_last
#print axioms JsProof.Test262.UsingOf.projected
#print axioms JsProof.Test262.UsingOf.Program
#print axioms JsProof.Test262.UsingOf.Outcome
#print axioms JsProof.Test262.UsingOf.action
#print axioms JsProof.Test262.UsingOf.Run
#print axioms JsProof.Test262.UsingOf.check
#print axioms JsProof.Test262.UsingOf.check_iff
#print axioms JsProof.Test262.UsingOf.untouched
#print axioms JsProof.Test262.UsingOf.null_completion
#print axioms JsProof.Test262.UsingOf.break_completion
#print axioms JsProof.Test262.UsingOf.result
#print axioms JsProof.Test262.UsingOf.number
#print axioms JsProof.Test262.UsingOf.capture
#print axioms JsProof.Test262.UsingOf.asyncBody
#print axioms JsProof.Test262.UsingOf.lexical
#print axioms JsProof.Test262.UsingOf.stopAt
#print axioms JsProof.Test262.UsingOf.parse
#print axioms JsProof.Test262.UsingOf.Pass
#print axioms JsProof.Test262.UsingOf.bothModes
#print axioms JsProof.Test262.UsingOf.pass_both
#print axioms JsProof.Test262.UsingOf.checked
#print axioms JsProof.Test262.UsingOf.replay
#print axioms JsProof.Test262.UsingOf.Tests.comma
#print axioms JsProof.Test262.UsingOf.Tests.invalid
#print axioms JsProof.Test262.UsingOf.Tests.crossed
#print axioms JsProof.Test262.UsingOf.Tests.awaited
#print axioms JsProof.Test262.UsingOf.Tests.intervening
#print axioms JsProof.Test262.UsingOf.Tests.sync
#print axioms JsProof.Test262.UsingOf.Tests.localOne
#print axioms JsProof.Test262.UsingOf.Tests.pair
#print axioms JsProof.Test262.UsingOf.Tests.repeated
#print axioms JsProof.Test262.UsingOf.Tests.line
#print axioms JsProof.Test262.UsingOf.Tests.script
#print axioms JsProof.Test262.UsingOf.Tests.readOnly
#print axioms JsProof.Test262.UsingOf.Tests.directive
