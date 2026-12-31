import Test262SmClassBuiltins
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassBuiltins.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def choices : Program := ⟨⟨true,true,true,true⟩,⟨2,true,false⟩,
  [.array .whole,.regexp .literal],[.promise,.data true]⟩
def decode (s : String) := ((lex s).toOption.bind one).map Prod.fst
example : approved choices = true := by kernel_rfl
example : checks choices false = 362 := by kernel_rfl
example : checks choices true = 371 := by kernel_rfl
example : approved {choices with properties:=⟨3,false,true⟩} = false := by kernel_rfl
example : approved {choices with properties:=⟨0,true,false⟩} = false := by kernel_rfl
example : approved {choices with assertions:=⟨false,true,true,true⟩} = false := by kernel_rfl
example : approved {choices with assertions:=⟨true,false,true,true⟩} = false := by kernel_rfl
example : approved {choices with assertions:=⟨true,true,false,true⟩} = false := by kernel_rfl
example : approved {choices with assertions:=⟨true,true,true,false⟩} = false := by kernel_rfl
example : decode "testBuiltin(Array, 3.0);" = some (.array .whole) := by kernel_rfl
example : decode "testBuiltin(Array, 3.1);" = none := by kernel_rfl
example : decode "testBuiltin(DataView);" = none := by kernel_rfl
example : decode "testBuiltin(Promise, _\n=>{});" = none := by kernel_rfl
example : decode "testBuiltin(RegExp, /Regexp Argument/g);" = none := by kernel_rfl
example : decode "testBuiltin(DataView, new ArrayBuffer());" = some (.data false) := by kernel_rfl
example : decode "testBuiltin(Promise, _=>{});" = some .promise := by kernel_rfl
example : decode "testBuiltin(Date, 5, 10);" = some (.date .components) := by kernel_rfl
example : decode "testBuiltin(Function, 'bad');" = none := by kernel_rfl
example : decode "testBuiltin(DataView,new ($262.createRealm().global.ArrayBuffer)());"
    = some (.data true) := by kernel_rfl
example : decode "testBuiltin(RegExp,/Regexp Argument/);" = some (.regexp .literal) := by kernel_rfl
example : ((lex "\nfunction testBuiltinInstanceIsInstanceOf (instance,builtin,class_) {\n  assert.sameValue(instance instanceof class_,true);\n  assert.sameValue(instance instanceof builtin,true);\n  if(builtin === Array) assert.sameValue(Array.isArray(instance),true);\n}\nfunction testBuiltinInstance (builtin,...args) {\n  class sub extends builtin {\n    constructor (...args) { super(...args); this.called=true; }\n  }\n  let instance=new sub(...args);\n  assert.sameValue(instance.called,true);\n  testBuiltinInstanceIsInstanceOf(instance,builtin,sub);\n}\n").toOption.bind assertHelpers).map Prod.fst =
    some ⟨true,true,true,true⟩ := by kernel_rfl
example : ((lex "\nfunction testBuiltinMultipleSubclasses (builtin,...args) {\n  function f(obj,prop) { assert.sameValue(obj.prop,prop); }\n  class sub1 extends builtin{};\n  class sub2 extends builtin{};\n  const prop1='A'; const prop2='B';\n  sub1.prototype.prop=prop1; sub2.prototype.prop=prop2;\n  let instance1=new sub1(...args);\n  let instance2=new sub2(...args);\n  testBuiltinInstanceIsInstanceOf(instance1,builtin,sub1);\n  for(let i=0;i<2;i++){ f(instance1,prop1); f(instance2,prop2); }\n}\nfunction testBuiltin (builtin,...args){\n  testBuiltinInstance(builtin,...args);\n  testBuiltinMultipleSubclasses(builtin,...args);\n}\n").toOption.bind pair).map Prod.fst =
    some ⟨2,true,false⟩ := by kernel_rfl
example : (lex "\nfunction testBuiltinTypedArrays(){\n  let typedArrays=[\n    Int8Array,Uint8Array,Uint8ClampedArray,\n    Int16Array,Uint16Array,Int32Array,Uint32Array,Float32Array,Float64Array];\n  for(let array of typedArrays) {\n    testBuiltin(array);\n    testBuiltin(array,5);\n    testBuiltin(array,new array());\n    testBuiltin(array,new ArrayBuffer());\n  }\n}\n").toOption.bind typed = some [] := by kernel_rfl
example : inspect "testBuiltin(Array);" = none := by kernel_rfl

end JsProof.Test262.SmClassBuiltins.Tests

#print axioms JsProof.Test262.SmClassBuiltins.Native
#print axioms JsProof.Test262.SmClassBuiltins.Collection
#print axioms JsProof.Test262.SmClassBuiltins.Clock
#print axioms JsProof.Test262.SmClassBuiltins.Pattern
#print axioms JsProof.Test262.SmClassBuiltins.Items
#print axioms JsProof.Test262.SmClassBuiltins.View
#print axioms JsProof.Test262.SmClassBuiltins.Job
#print axioms JsProof.Test262.SmClassBuiltins.Expectations
#print axioms JsProof.Test262.SmClassBuiltins.Pair
#print axioms JsProof.Test262.SmClassBuiltins.Program
#print axioms JsProof.Test262.SmClassBuiltins.Columns
#print axioms JsProof.Test262.SmClassBuiltins.column
#print axioms JsProof.Test262.SmClassBuiltins.allJobs
#print axioms JsProof.Test262.SmClassBuiltins.Job.isArray
#print axioms JsProof.Test262.SmClassBuiltins.Job.checks
#print axioms JsProof.Test262.SmClassBuiltins.checks
#print axioms JsProof.Test262.SmClassBuiltins.dots
#print axioms JsProof.Test262.SmClassBuiltins.less
#print axioms JsProof.Test262.SmClassBuiltins.regex
#print axioms JsProof.Test262.SmClassBuiltins.piece
#print axioms JsProof.Test262.SmClassBuiltins.scheme
#print axioms JsProof.Test262.SmClassBuiltins.lex
#print axioms JsProof.Test262.SmClassBuiltins.same
#print axioms JsProof.Test262.SmClassBuiltins.check
#print axioms JsProof.Test262.SmClassBuiltins.inspectClass
#print axioms JsProof.Test262.SmClassBuiltins.argsHeader
#print axioms JsProof.Test262.SmClassBuiltins.assertHelpers
#print axioms JsProof.Test262.SmClassBuiltins.inherited
#print axioms JsProof.Test262.SmClassBuiltins.marker
#print axioms JsProof.Test262.SmClassBuiltins.write
#print axioms JsProof.Test262.SmClassBuiltins.instantiate
#print axioms JsProof.Test262.SmClassBuiltins.read
#print axioms JsProof.Test262.SmClassBuiltins.pair
#print axioms JsProof.Test262.SmClassBuiltins.spreadTo
#print axioms JsProof.Test262.SmClassBuiltins.helpers
#print axioms JsProof.Test262.SmClassBuiltins.roster
#print axioms JsProof.Test262.SmClassBuiltins.typed
#print axioms JsProof.Test262.SmClassBuiltins.empty
#print axioms JsProof.Test262.SmClassBuiltins.terminated
#print axioms JsProof.Test262.SmClassBuiltins.supplied
#print axioms JsProof.Test262.SmClassBuiltins.one
#print axioms JsProof.Test262.SmClassBuiltins.group
#print axioms JsProof.Test262.SmClassBuiltins.parse
#print axioms JsProof.Test262.SmClassBuiltins.Items.values
#print axioms JsProof.Test262.SmClassBuiltins.View.values
#print axioms JsProof.Test262.SmClassBuiltins.Job.values
#print axioms JsProof.Test262.SmClassBuiltins.width
#print axioms JsProof.Test262.SmClassBuiltins.Items.length
#print axioms JsProof.Test262.SmClassBuiltins.Items.stored
#print axioms JsProof.Test262.SmClassBuiltins.Items.object
#print axioms JsProof.Test262.SmClassBuiltins.array_items
#print axioms JsProof.Test262.SmClassBuiltins.View.size
#print axioms JsProof.Test262.SmClassBuiltins.View.storage
#print axioms JsProof.Test262.SmClassBuiltins.View.slot
#print axioms JsProof.Test262.SmClassBuiltins.View.capacity
#print axioms JsProof.Test262.SmClassBuiltins.Backed
#print axioms JsProof.Test262.SmClassBuiltins.backed
#print axioms JsProof.Test262.SmClassBuiltins.dataInput
#print axioms JsProof.Test262.SmClassBuiltins.DataSlot
#print axioms JsProof.Test262.SmClassBuiltins.accepts_foreign
#print axioms JsProof.Test262.SmClassBuiltins.NoopExecutor
#print axioms JsProof.Test262.SmClassBuiltins.Layout
#print axioms JsProof.Test262.SmClassBuiltins.Job.shape
#print axioms JsProof.Test262.SmClassBuiltins.Initiated
#print axioms JsProof.Test262.SmClassBuiltins.initiates
#print axioms JsProof.Test262.SmClassBuiltins.Initiated.arguments
#print axioms JsProof.Test262.SmClassBuiltins.hasInstance
#print axioms JsProof.Test262.SmClassBuiltins.hook
#print axioms JsProof.Test262.SmClassBuiltins.parents
#print axioms JsProof.Test262.SmClassBuiltins.ctorParent
#print axioms JsProof.Test262.SmClassBuiltins.root
#print axioms JsProof.Test262.SmClassBuiltins.realm
#print axioms JsProof.Test262.SmClassBuiltins.base
#print axioms JsProof.Test262.SmClassBuiltins.declared
#print axioms JsProof.Test262.SmClassBuiltins.raw
#print axioms JsProof.Test262.SmClassBuiltins.marked
#print axioms JsProof.Test262.SmClassBuiltins.left
#print axioms JsProof.Test262.SmClassBuiltins.right
#print axioms JsProof.Test262.SmClassBuiltins.tag
#print axioms JsProof.Test262.SmClassBuiltins.wrote
#print axioms JsProof.Test262.SmClassBuiltins.tagged
#print axioms JsProof.Test262.SmClassBuiltins.first
#print axioms JsProof.Test262.SmClassBuiltins.last
#print axioms JsProof.Test262.SmClassBuiltins.Derives
#print axioms JsProof.Test262.SmClassBuiltins.derives
#print axioms JsProof.Test262.SmClassBuiltins.build
#print axioms JsProof.Test262.SmClassBuiltins.plan
#print axioms JsProof.Test262.SmClassBuiltins.Made
#print axioms JsProof.Test262.SmClassBuiltins.created
#print axioms JsProof.Test262.SmClassBuiltins.older
#print axioms JsProof.Test262.SmClassBuiltins.newer
#print axioms JsProof.Test262.SmClassBuiltins.flag_written
#print axioms JsProof.Test262.SmClassBuiltins.left_write
#print axioms JsProof.Test262.SmClassBuiltins.right_write
#print axioms JsProof.Test262.SmClassBuiltins.called
#print axioms JsProof.Test262.SmClassBuiltins.first_tag
#print axioms JsProof.Test262.SmClassBuiltins.second_tag
#print axioms JsProof.Test262.SmClassBuiltins.siblings
#print axioms JsProof.Test262.SmClassBuiltins.Setup
#print axioms JsProof.Test262.SmClassBuiltins.setup
#print axioms JsProof.Test262.SmClassBuiltins.ops
#print axioms JsProof.Test262.SmClassBuiltins.classified
#print axioms JsProof.Test262.SmClassBuiltins.brands
#print axioms JsProof.Test262.SmClassBuiltins.Both
#print axioms JsProof.Test262.SmClassBuiltins.explicit_sub
#print axioms JsProof.Test262.SmClassBuiltins.explicit_base
#print axioms JsProof.Test262.SmClassBuiltins.default_sub
#print axioms JsProof.Test262.SmClassBuiltins.default_base
#print axioms JsProof.Test262.SmClassBuiltins.first_test
#print axioms JsProof.Test262.SmClassBuiltins.second_test
#print axioms JsProof.Test262.SmClassBuiltins.cross_rejected
#print axioms JsProof.Test262.SmClassBuiltins.typedObject
#print axioms JsProof.Test262.SmClassBuiltins.population
#print axioms JsProof.Test262.SmClassBuiltins.columns
#print axioms JsProof.Test262.SmClassBuiltins.row
#print axioms JsProof.Test262.SmClassBuiltins.page
#print axioms JsProof.Test262.SmClassBuiltins.absent
#print axioms JsProof.Test262.SmClassBuiltins.Expanded
#print axioms JsProof.Test262.SmClassBuiltins.expands
#print axioms JsProof.Test262.SmClassBuiltins.Site
#print axioms JsProof.Test262.SmClassBuiltins.sites
#print axioms JsProof.Test262.SmClassBuiltins.Relays
#print axioms JsProof.Test262.SmClassBuiltins.relays
#print axioms JsProof.Test262.SmClassBuiltins.expected
#print axioms JsProof.Test262.SmClassBuiltins.Compare
#print axioms JsProof.Test262.SmClassBuiltins.Stable
#print axioms JsProof.Test262.SmClassBuiltins.compare_iff
#print axioms JsProof.Test262.SmClassBuiltins.stable_iff
#print axioms JsProof.Test262.SmClassBuiltins.Valid
#print axioms JsProof.Test262.SmClassBuiltins.Ran
#print axioms JsProof.Test262.SmClassBuiltins.eligible
#print axioms JsProof.Test262.SmClassBuiltins.matchesArray
#print axioms JsProof.Test262.SmClassBuiltins.eligible_iff
#print axioms JsProof.Test262.SmClassBuiltins.ran_iff
#print axioms JsProof.Test262.SmClassBuiltins.World
#print axioms JsProof.Test262.SmClassBuiltins.iterator
#print axioms JsProof.Test262.SmClassBuiltins.Active
#print axioms JsProof.Test262.SmClassBuiltins.preserved
#print axioms JsProof.Test262.SmClassBuiltins.Roster
#print axioms JsProof.Test262.SmClassBuiltins.roster_exact
#print axioms JsProof.Test262.SmClassBuiltins.Series
#print axioms JsProof.Test262.SmClassBuiltins.Visits
#print axioms JsProof.Test262.SmClassBuiltins.one_column
#print axioms JsProof.Test262.SmClassBuiltins.interleaved
#print axioms JsProof.Test262.SmClassBuiltins.Typed
#print axioms JsProof.Test262.SmClassBuiltins.visited
#print axioms JsProof.Test262.SmClassBuiltins.approved
#print axioms JsProof.Test262.SmClassBuiltins.Runs
#print axioms JsProof.Test262.SmClassBuiltins.Typed.enough
#print axioms JsProof.Test262.SmClassBuiltins.series_iff
#print axioms JsProof.Test262.SmClassBuiltins.approved_iff
#print axioms JsProof.Test262.SmClassBuiltins.many_columns
#print axioms JsProof.Test262.SmClassBuiltins.Runs.each
#print axioms JsProof.Test262.SmClassBuiltins.counts
#print axioms JsProof.Test262.SmClassBuiltins.Pass
#print axioms JsProof.Test262.SmClassBuiltins.verified
#print axioms JsProof.Test262.SmClassBuiltins.Pass.replay
