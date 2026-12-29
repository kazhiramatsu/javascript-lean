import Test262ObjectAttributes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ObjectAttributes.Tests

def test (s : String) (sloppy := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => if sloppy then single p else check p


def unable := "var __e=Math.E;Math.E=9;if(Math.E!==__e){throw new Test262Error('changed');}"

theorem readonly_ordinary : test unable true = true := by kernel_rfl
theorem readonly_strict : test unable = false := by kernel_rfl

def denied (b : String) :=
  "if(delete Number.NaN!==" ++ b ++ "){throw new Test262Error('lost'+(delete Number.NaN));};" ++
  "if(typeof(Number.NaN)==='undefined'){throw new Test262Error('gone');};"

theorem permanent : test (denied "false") true = true := by kernel_rfl
theorem changed_status : test (denied "true") true = false := by kernel_rfl

def forNumber (separator : String) :=
  "var count=0;for(p in Number)count" ++ separator ++
  "++;if(count>1){throw new Test262Error('extra'+(count));}"

theorem empty : test (forNumber "") = true := by kernel_rfl
theorem broken_update : test (forNumber "/*\n*/") = false := by kernel_rfl

def exampleOf (last : String) :=
  "var obj={bar:false,some:5,foo:'a'};var count=0;for(var property in obj) count++;" ++
  "if(count!==3){throw new Test262Error('one'+(count));}" ++
  "var obj_={bar:true};obj_.some=7;obj_.foo='b';count=0;for(property in obj_)count++;" ++
  "if(count!==3){throw new Test262Error('two'+(count));}" ++
  "var obj__=new Object();obj__.bar=false;obj__.some=3;obj__.foo='c';count=0;for(property in obj__)count++;" ++
  "if(count!==" ++ last ++ "){throw new Test262Error('three'+(count));}"

theorem three_routes : test (exampleOf "3") = true := by kernel_rfl
theorem last_mismatch : test (exampleOf "4") = false := by kernel_rfl
theorem trailing : test (unable ++ "arbitrary();") true = false := by kernel_rfl

end JsProof.Test262.ObjectAttributes.Tests

#print axioms JsProof.Test262.ObjectAttributes.prepare
#print axioms JsProof.Test262.ObjectAttributes.attempt
#print axioms JsProof.Test262.ObjectAttributes.remove
#print axioms JsProof.Test262.ObjectAttributes.locked
#print axioms JsProof.Test262.ObjectAttributes.math
#print axioms JsProof.Test262.ObjectAttributes.number
#print axioms JsProof.Test262.ObjectAttributes.math_locked
#print axioms JsProof.Test262.ObjectAttributes.nan_locked
#print axioms JsProof.Test262.ObjectAttributes.remember
#print axioms JsProof.Test262.ObjectAttributes.saved
#print axioms JsProof.Test262.ObjectAttributes.preserved
#print axioms JsProof.Test262.ObjectAttributes.saved_both
#print axioms JsProof.Test262.ObjectAttributes.deleted
#print axioms JsProof.Test262.ObjectAttributes.deleted_iff
#print axioms JsProof.Test262.ObjectAttributes.three
#print axioms JsProof.Test262.ObjectAttributes.add
#print axioms JsProof.Test262.ObjectAttributes.adjusted
#print axioms JsProof.Test262.ObjectAttributes.actions
#print axioms JsProof.Test262.ObjectAttributes.update
#print axioms JsProof.Test262.ObjectAttributes.Updated
#print axioms JsProof.Test262.ObjectAttributes.update_iff
#print axioms JsProof.Test262.ObjectAttributes.iterate
#print axioms JsProof.Test262.ObjectAttributes.actual
#print axioms JsProof.Test262.ObjectAttributes.unentered
#print axioms JsProof.Test262.ObjectAttributes.initialized
#print axioms JsProof.Test262.ObjectAttributes.hiddenWalk
#print axioms JsProof.Test262.ObjectAttributes.untouched
#print axioms JsProof.Test262.ObjectAttributes.invisible
#print axioms JsProof.Test262.ObjectAttributes.hiddenCount
#print axioms JsProof.Test262.ObjectAttributes.hidden_safe
#print axioms JsProof.Test262.ObjectAttributes.Data
#print axioms JsProof.Test262.ObjectAttributes.Data.partialObject
#print axioms JsProof.Test262.ObjectAttributes.Data.object
#print axioms JsProof.Test262.ObjectAttributes.layout
#print axioms JsProof.Test262.ObjectAttributes.Form
#print axioms JsProof.Test262.ObjectAttributes.Form.binding
#print axioms JsProof.Test262.ObjectAttributes.literal
#print axioms JsProof.Test262.ObjectAttributes.freshObject
#print axioms JsProof.Test262.ObjectAttributes.field
#print axioms JsProof.Test262.ObjectAttributes.field_iff
#print axioms JsProof.Test262.ObjectAttributes.complete
#print axioms JsProof.Test262.ObjectAttributes.create
#print axioms JsProof.Test262.ObjectAttributes.Observation
#print axioms JsProof.Test262.ObjectAttributes.measure
#print axioms JsProof.Test262.ObjectAttributes.Measured
#print axioms JsProof.Test262.ObjectAttributes.measure_sound
#print axioms JsProof.Test262.ObjectAttributes.names
#print axioms JsProof.Test262.ObjectAttributes.initial
#print axioms JsProof.Test262.ObjectAttributes.bind
#print axioms JsProof.Test262.ObjectAttributes.current
#print axioms JsProof.Test262.ObjectAttributes.assigned
#print axioms JsProof.Test262.ObjectAttributes.extended
#print axioms JsProof.Test262.ObjectAttributes.constructed
#print axioms JsProof.Test262.ObjectAttributes.afterFirst
#print axioms JsProof.Test262.ObjectAttributes.afterSecond
#print axioms JsProof.Test262.ObjectAttributes.afterThird
#print axioms JsProof.Test262.ObjectAttributes.result
#print axioms JsProof.Test262.ObjectAttributes.literal_run
#print axioms JsProof.Test262.ObjectAttributes.extend_run
#print axioms JsProof.Test262.ObjectAttributes.construct_run
#print axioms JsProof.Test262.ObjectAttributes.preserved_all
#print axioms JsProof.Test262.ObjectAttributes.Trial
#print axioms JsProof.Test262.ObjectAttributes.Trial.agrees
#print axioms JsProof.Test262.ObjectAttributes.inspect
#print axioms JsProof.Test262.ObjectAttributes.inspected
#print axioms JsProof.Test262.ObjectAttributes.Program
#print axioms JsProof.Test262.ObjectAttributes.Program.sloppy
#print axioms JsProof.Test262.ObjectAttributes.final
#print axioms JsProof.Test262.ObjectAttributes.execute
#print axioms JsProof.Test262.ObjectAttributes.succeeds
#print axioms JsProof.Test262.ObjectAttributes.no_target
#print axioms JsProof.Test262.ObjectAttributes.realized
#print axioms JsProof.Test262.ObjectAttributes.three_visits
#print axioms JsProof.Test262.ObjectAttributes.Tokens
#print axioms JsProof.Test262.ObjectAttributes.readPart
#print axioms JsProof.Test262.ObjectAttributes.lex
#print axioms JsProof.Test262.ObjectAttributes.Read.integer
#print axioms JsProof.Test262.ObjectAttributes.Read.boolean
#print axioms JsProof.Test262.ObjectAttributes.Read.diagnostic
#print axioms JsProof.Test262.ObjectAttributes.Read.fixed
#print axioms JsProof.Test262.ObjectAttributes.Read.deleted
#print axioms JsProof.Test262.ObjectAttributes.Read.count
#print axioms JsProof.Test262.ObjectAttributes.Read.fromNumber
#print axioms JsProof.Test262.ObjectAttributes.Read.trial
#print axioms JsProof.Test262.ObjectAttributes.Read.literal
#print axioms JsProof.Test262.ObjectAttributes.Read.finish
#print axioms JsProof.Test262.ObjectAttributes.Read.extend
#print axioms JsProof.Test262.ObjectAttributes.Read.construct
#print axioms JsProof.Test262.ObjectAttributes.Read.objects
#print axioms JsProof.Test262.ObjectAttributes.Read.script
#print axioms JsProof.Test262.ObjectAttributes.parse
#print axioms JsProof.Test262.ObjectAttributes.parse_iff
#print axioms JsProof.Test262.ObjectAttributes.no_entries
#print axioms JsProof.Test262.ObjectAttributes.check
#print axioms JsProof.Test262.ObjectAttributes.single
#print axioms JsProof.Test262.ObjectAttributes.Pass
#print axioms JsProof.Test262.ObjectAttributes.pass
#print axioms JsProof.Test262.ObjectAttributes.pass_both
#print axioms JsProof.Test262.ObjectAttributes.pass_sloppy
#print axioms JsProof.Test262.ObjectAttributes.replay
#print axioms JsProof.Test262.ObjectAttributes.Tests.readonly_ordinary
#print axioms JsProof.Test262.ObjectAttributes.Tests.readonly_strict
#print axioms JsProof.Test262.ObjectAttributes.Tests.permanent
#print axioms JsProof.Test262.ObjectAttributes.Tests.changed_status
#print axioms JsProof.Test262.ObjectAttributes.Tests.empty
#print axioms JsProof.Test262.ObjectAttributes.Tests.broken_update
#print axioms JsProof.Test262.ObjectAttributes.Tests.three_routes
#print axioms JsProof.Test262.ObjectAttributes.Tests.last_mismatch
#print axioms JsProof.Test262.ObjectAttributes.Tests.trailing
