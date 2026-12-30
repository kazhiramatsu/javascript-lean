import Test262SmClassBound
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassBound.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def program : Program := ⟨GeneratorMeta.ascii "x",bodyText,true,⟨5,6,11⟩,⟨2,11,13⟩,3,4⟩
example : approved program = true := by kernel_rfl
example : approved {program with parameter:=GeneratorMeta.ascii "y"} = false := by kernel_rfl
example : approved {program with source:=GeneratorMeta.ascii "return x + this.bar"} = false := by kernel_rfl
example : approved {program with first:=⟨5,6,15⟩} = false := by kernel_rfl
example : approved {program with detached:=⟨2,11,11⟩} = false := by kernel_rfl
example : approved {program with instanceOf:=false} = false := by kernel_rfl
example : approved {program with inner:=0} = false := by kernel_rfl
example : approved {program with outer:=0} = false := by kernel_rfl
example : BoundClass.Used (prefixValues 3) (prefixValues 4) := BoundClass.used _ _
example : (BoundClass.binding [GeneratorMeta.num 5]).construct 8 .ordinary BoundClass.base BoundClass.child [GeneratorMeta.num 6] 11
    = some (.normal 12,BoundClass.result) := by kernel_rfl

example : inspect "class func extends Function{}\nlet inst=new func('x','return this.bar + x');\nlet bound=inst.bind({bar:7},2);\nassert.sameValue(bound instanceof func,true);\nassert.sameValue(bound(),9);\nObject.setPrototypeOf(inst,null);\nbound=Function.prototype.bind.call(inst,{bar:13},4);\nassert.sameValue(Object.getPrototypeOf(bound),null);\nassert.sameValue(bound(),17);\nfunction toBind(){}\nvar boundArgs=[];\nfor(let i=0;i<2;i++){\nboundArgs.push(i);\nlet bound=toBind.bind(undefined,...boundArgs);\nbound.prototype={};\nclass test extends bound{};\nlet passedArgs=[];\nfor(let j=0;j<3;j++){\npassedArgs.push(j);\nassert.sameValue(Object.getPrototypeOf(new test(...passedArgs)),test.prototype);\n}}" = some true := by kernel_rfl
example : inspect "class func extends Function{} let inst=new func('y','return this.bar + x');garbage" = none := by kernel_rfl

end JsProof.Test262.SmClassBound.Tests

#print axioms JsProof.Test262.SmClassBound.lex
#print axioms JsProof.Test262.SmClassBound.piece
#print axioms JsProof.Test262.SmClassBound.scheme
#print axioms JsProof.Test262.SmClassBound.Experiment
#print axioms JsProof.Test262.SmClassBound.Program
#print axioms JsProof.Test262.SmClassBound.captures
#print axioms JsProof.Test262.SmClassBound.assertion
#print axioms JsProof.Test262.SmClassBound.loop
#print axioms JsProof.Test262.SmClassBound.append
#print axioms JsProof.Test262.SmClassBound.parse
#print axioms JsProof.Test262.SmClassBound.bodyText
#print axioms JsProof.Test262.SmClassBound.readBody
#print axioms JsProof.Test262.SmClassBound.legal
#print axioms JsProof.Test262.SmClassBound.Spelled
#print axioms JsProof.Test262.SmClassBound.legal_iff
#print axioms JsProof.Test262.SmClassBound.realm
#print axioms JsProof.Test262.SmClassBound.derived
#print axioms JsProof.Test262.SmClassBound.dynamic
#print axioms JsProof.Test262.SmClassBound.initial
#print axioms JsProof.Test262.SmClassBound.create
#print axioms JsProof.Test262.SmClassBound.invoke
#print axioms JsProof.Test262.SmClassBound.FunctionSubclass
#print axioms JsProof.Test262.SmClassBound.created
#print axioms JsProof.Test262.SmClassBound.instanceOps
#print axioms JsProof.Test262.SmClassBound.receiver
#print axioms JsProof.Test262.SmClassBound.captured
#print axioms JsProof.Test262.SmClassBound.bound
#print axioms JsProof.Test262.SmClassBound.first
#print axioms JsProof.Test262.SmClassBound.detached
#print axioms JsProof.Test262.SmClassBound.last
#print axioms JsProof.Test262.SmClassBound.Wrapper
#print axioms JsProof.Test262.SmClassBound.Wrapped
#print axioms JsProof.Test262.SmClassBound.first_wrapper
#print axioms JsProof.Test262.SmClassBound.second_wrapper
#print axioms JsProof.Test262.SmClassBound.wraps
#print axioms JsProof.Test262.SmClassBound.body
#print axioms JsProof.Test262.SmClassBound.executes
#print axioms JsProof.Test262.SmClassBound.result
#print axioms JsProof.Test262.SmClassBound.Returned
#print axioms JsProof.Test262.SmClassBound.result_iff
#print axioms JsProof.Test262.SmClassBound.Calls
#print axioms JsProof.Test262.SmClassBound.calls
#print axioms JsProof.Test262.SmClassBound.calls_iff
#print axioms JsProof.Test262.SmClassBound.prefixValues
#print axioms JsProof.Test262.SmClassBound.slot
#print axioms JsProof.Test262.SmClassBound.extend
#print axioms JsProof.Test262.SmClassBound.ramp
#print axioms JsProof.Test262.SmClassBound.Shape
#print axioms JsProof.Test262.SmClassBound.field
#print axioms JsProof.Test262.SmClassBound.shape
#print axioms JsProof.Test262.SmClassBound.page
#print axioms JsProof.Test262.SmClassBound.Pushed
#print axioms JsProof.Test262.SmClassBound.pushed
#print axioms JsProof.Test262.SmClassBound.prefix_length
#print axioms JsProof.Test262.SmClassBound.item_append
#print axioms JsProof.Test262.SmClassBound.at_prefix
#print axioms JsProof.Test262.SmClassBound.Expanded
#print axioms JsProof.Test262.SmClassBound.expanded
#print axioms JsProof.Test262.SmClassBound.Added
#print axioms JsProof.Test262.SmClassBound.added
#print axioms JsProof.Test262.SmClassBound.BoundClass.start
#print axioms JsProof.Test262.SmClassBound.BoundClass.wrapper
#print axioms JsProof.Test262.SmClassBound.BoundClass.named
#print axioms JsProof.Test262.SmClassBound.BoundClass.ready
#print axioms JsProof.Test262.SmClassBound.BoundClass.wired
#print axioms JsProof.Test262.SmClassBound.BoundClass.child
#print axioms JsProof.Test262.SmClassBound.BoundClass.shell
#print axioms JsProof.Test262.SmClassBound.BoundClass.withLength
#print axioms JsProof.Test262.SmClassBound.BoundClass.arity
#print axioms JsProof.Test262.SmClassBound.BoundClass.metadata
#print axioms JsProof.Test262.SmClassBound.BoundClass.selection
#print axioms JsProof.Test262.SmClassBound.BoundClass.Installed
#print axioms JsProof.Test262.SmClassBound.BoundClass.installs
#print axioms JsProof.Test262.SmClassBound.BoundClass.no_wire
#print axioms JsProof.Test262.SmClassBound.BoundClass.binding
#print axioms JsProof.Test262.SmClassBound.BoundClass.base
#print axioms JsProof.Test262.SmClassBound.BoundClass.dispatch
#print axioms JsProof.Test262.SmClassBound.BoundClass.plan
#print axioms JsProof.Test262.SmClassBound.BoundClass.result
#print axioms JsProof.Test262.SmClassBound.BoundClass.forwarded
#print axioms JsProof.Test262.SmClassBound.BoundClass.self
#print axioms JsProof.Test262.SmClassBound.BoundClass.Used
#print axioms JsProof.Test262.SmClassBound.BoundClass.used
#print axioms JsProof.Test262.SmClassBound.Inner
#print axioms JsProof.Test262.SmClassBound.Outer
#print axioms JsProof.Test262.SmClassBound.Grid
#print axioms JsProof.Test262.SmClassBound.grid
#print axioms JsProof.Test262.SmClassBound.final_args
#print axioms JsProof.Test262.SmClassBound.valid
#print axioms JsProof.Test262.SmClassBound.approved
#print axioms JsProof.Test262.SmClassBound.Runs
#print axioms JsProof.Test262.SmClassBound.approved_iff
#print axioms JsProof.Test262.SmClassBound.Runs.each
#print axioms JsProof.Test262.SmClassBound.Pass
#print axioms JsProof.Test262.SmClassBound.verified
#print axioms JsProof.Test262.SmClassBound.Pass.replay
