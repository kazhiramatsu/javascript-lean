import Test262TargetSuper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.TargetSuper.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var baseNewTarget,parentNewTarget;\nclass Base{constructor(){baseNewTarget=new.target;}}\nclass Parent extends Base{constructor(){parentNewTarget=new.target;super();}}\nclass Child extends Parent{constructor(){super();}}\nnew Child();\nassert.sameValue(parentNewTarget,Child,\"first\");\nassert.sameValue(baseNewTarget,Child,\"second\");" = some true := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super();super.attr;}}\nnew Child();assert.sameValue(newTarget,undefined);" = some true := by kernel_rfl
example : inspect "var baseNewTarget,parentNewTarget;\nclass Base{constructor(){baseNewTarget=new.target;}}\nclass Parent extends Base{constructor(){parentNewTarget=new.target;super();}}\nclass Child extends Parent{constructor(){super();}}\nnew Child();\nassert.sameValue(parentNewTarget,Parent,\"first\");\nassert.sameValue(baseNewTarget,Child,\"second\");" = some false := by kernel_rfl
example : inspect "var baseNewTarget,parentNewTarget;\nclass Base{constructor(){baseNewTarget=new.target;}}\nclass Parent extends Base{constructor(){parentNewTarget=new.target;super();}}\nclass Child extends Parent{constructor(){super();}}\nnew Child();\nassert.sameValue(parentNewTarget,Child,\"first\");\nassert.sameValue(baseNewTarget,Base,\"second\");" = some false := by kernel_rfl
example : inspect "var baseNewTarget,parentNewTarget;\nclass Base{constructor(){baseNewTarget=new.target;}}\nclass Parent extends Base{constructor(){parentNewTarget=new.target;super();}}\nclass Child extends Base{constructor(){super();}}\nnew Child();\nassert.sameValue(parentNewTarget,Child,\"first\");\nassert.sameValue(baseNewTarget,Child,\"second\");" = none := by kernel_rfl
example : inspect "var baseNewTarget,parentNewTarget;\nclass Base{constructor(){baseNewTarget=new.target;}}\nclass Parent extends Base{constructor(){parentNewTarget=new.target;}}\nclass Child extends Parent{constructor(){super();}}\nnew Child();\nassert.sameValue(parentNewTarget,Child,\"first\");\nassert.sameValue(baseNewTarget,Child,\"second\");" = none := by kernel_rfl
example : inspect "var baseNewTarget,parentNewTarget;\nclass Base{constructor(){baseNewTarget=new.target;}}\nclass Parent extends Base{constructor(){parentNewTarget=new.target;super();}}\nclass Child extends Parent{constructor(){super();}}\nnew Parent();\nassert.sameValue(parentNewTarget,Child,\"first\");\nassert.sameValue(baseNewTarget,Child,\"second\");" = none := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super();super.attr;}}\nnew Child();assert.sameValue(newTarget,Parent);" = some false := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super();super.attr;}}\nnew Child();assert.sameValue(newTarget,Child);" = some false := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super();super.attr;}}\nnew Child();assert.sameValue(newTarget,Base);" = none := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super.attr;super();}}\nnew Child();assert.sameValue(newTarget,undefined);" = none := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super();this.attr;}}\nnew Child();assert.sameValue(newTarget,undefined);" = none := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{static get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super();super.attr;}}\nnew Child();assert.sameValue(newTarget,undefined);" = none := by kernel_rfl
example : inspect "var newTarget=null;\nclass Parent{get attr(){newTarget=new.target;}}\nclass Child extends Parent{constructor(){super();super.attr;}}\nnew Child();assert.sameValue(newTarget,undefined);new Parent();" = none := by kernel_rfl

end JsProof.Test262.TargetSuper.Tests

#print axioms JsProof.Test262.TargetSuper.Why
#print axioms JsProof.Test262.TargetSuper.State
#print axioms JsProof.Test262.TargetSuper.Reply
#print axioms JsProof.Test262.TargetSuper.Build
#print axioms JsProof.Test262.TargetSuper.Evaluate
#print axioms JsProof.Test262.TargetSuper.value
#print axioms JsProof.Test262.TargetSuper.parent
#print axioms JsProof.Test262.TargetSuper.invoke
#print axioms JsProof.Test262.TargetSuper.bind
#print axioms JsProof.Test262.TargetSuper.args
#print axioms JsProof.Test262.TargetSuper.ops
#print axioms JsProof.Test262.TargetSuper.Ran
#print axioms JsProof.Test262.TargetSuper.super_enter
#print axioms JsProof.Test262.TargetSuper.super_again
#print axioms JsProof.Test262.TargetSuper.forward
#print axioms JsProof.Test262.TargetSuper.proto
#print axioms JsProof.Test262.TargetSuper.constructor
#print axioms JsProof.Test262.TargetSuper.fresh
#print axioms JsProof.Test262.TargetSuper.origin
#print axioms JsProof.Test262.TargetSuper.inherited
#print axioms JsProof.Test262.TargetSuper.extendsFrom
#print axioms JsProof.Test262.TargetSuper.heritage
#print axioms JsProof.Test262.TargetSuper.materialized
#print axioms JsProof.Test262.TargetSuper.Binding
#print axioms JsProof.Test262.TargetSuper.reserve
#print axioms JsProof.Test262.TargetSuper.commit
#print axioms JsProof.Test262.TargetSuper.lexically
#print axioms JsProof.Test262.TargetSuper.baseBody
#print axioms JsProof.Test262.TargetSuper.build
#print axioms JsProof.Test262.TargetSuper.noBody
#print axioms JsProof.Test262.TargetSuper.explicit
#print axioms JsProof.Test262.TargetSuper.explicit_done
#print axioms JsProof.Test262.TargetSuper.Constructor.b
#print axioms JsProof.Test262.TargetSuper.Constructor.p
#print axioms JsProof.Test262.TargetSuper.Constructor.one
#print axioms JsProof.Test262.TargetSuper.Constructor.vars
#print axioms JsProof.Test262.TargetSuper.Constructor.declared
#print axioms JsProof.Test262.TargetSuper.Constructor.base
#print axioms JsProof.Test262.TargetSuper.Constructor.par
#print axioms JsProof.Test262.TargetSuper.Constructor.child
#print axioms JsProof.Test262.TargetSuper.Constructor.names
#print axioms JsProof.Test262.TargetSuper.Constructor.target
#print axioms JsProof.Test262.TargetSuper.Constructor.logged
#print axioms JsProof.Test262.TargetSuper.Constructor.before
#print axioms JsProof.Test262.TargetSuper.Constructor.born
#print axioms JsProof.Test262.TargetSuper.Constructor.after
#print axioms JsProof.Test262.TargetSuper.Constructor.Layout
#print axioms JsProof.Test262.TargetSuper.Constructor.layout
#print axioms JsProof.Test262.TargetSuper.Constructor.baseBuild
#print axioms JsProof.Test262.TargetSuper.Constructor.runParent
#print axioms JsProof.Test262.TargetSuper.Constructor.Record
#print axioms JsProof.Test262.TargetSuper.Constructor.record
#print axioms JsProof.Test262.TargetSuper.Constructor.ChildStep
#print axioms JsProof.Test262.TargetSuper.Constructor.ParentStep
#print axioms JsProof.Test262.TargetSuper.Constructor.Complete
#print axioms JsProof.Test262.TargetSuper.Constructor.complete
#print axioms JsProof.Test262.TargetSuper.Accessor.attr
#print axioms JsProof.Test262.TargetSuper.Accessor.declared
#print axioms JsProof.Test262.TargetSuper.Accessor.shell
#print axioms JsProof.Test262.TargetSuper.Accessor.method
#print axioms JsProof.Test262.TargetSuper.Accessor.literal
#print axioms JsProof.Test262.TargetSuper.Accessor.full
#print axioms JsProof.Test262.TargetSuper.Accessor.par
#print axioms JsProof.Test262.TargetSuper.Accessor.child
#print axioms JsProof.Test262.TargetSuper.Accessor.names
#print axioms JsProof.Test262.TargetSuper.Accessor.target
#print axioms JsProof.Test262.TargetSuper.Accessor.receiver
#print axioms JsProof.Test262.TargetSuper.Accessor.built
#print axioms JsProof.Test262.TargetSuper.Accessor.done
#print axioms JsProof.Test262.TargetSuper.Accessor.Layout
#print axioms JsProof.Test262.TargetSuper.Accessor.layout
#print axioms JsProof.Test262.TargetSuper.Accessor.base
#print axioms JsProof.Test262.TargetSuper.Accessor.ctor
#print axioms JsProof.Test262.TargetSuper.Accessor.getter
#print axioms JsProof.Test262.TargetSuper.Accessor.hooks
#print axioms JsProof.Test262.TargetSuper.Accessor.pending
#print axioms JsProof.Test262.TargetSuper.Accessor.location
#print axioms JsProof.Test262.TargetSuper.Accessor.constant
#print axioms JsProof.Test262.TargetSuper.Accessor.Selected
#print axioms JsProof.Test262.TargetSuper.Accessor.selected
#print axioms JsProof.Test262.TargetSuper.lex
#print axioms JsProof.Test262.TargetSuper.Name
#print axioms JsProof.Test262.TargetSuper.Name.inConstructor
#print axioms JsProof.Test262.TargetSuper.Name.inProperty
#print axioms JsProof.Test262.TargetSuper.Program
#print axioms JsProof.Test262.TargetSuper.approved
#print axioms JsProof.Test262.TargetSuper.Observed
#print axioms JsProof.Test262.TargetSuper.evaluated
#print axioms JsProof.Test262.TargetSuper.assertion
#print axioms JsProof.Test262.TargetSuper.classHead
#print axioms JsProof.Test262.TargetSuper.ctor
#print axioms JsProof.Test262.TargetSuper.child
#print axioms JsProof.Test262.TargetSuper.superCall
#print axioms JsProof.Test262.TargetSuper.create
#print axioms JsProof.Test262.TargetSuper.record
#print axioms JsProof.Test262.TargetSuper.constructors
#print axioms JsProof.Test262.TargetSuper.getter
#print axioms JsProof.Test262.TargetSuper.parse
#print axioms JsProof.Test262.TargetSuper.Pass
#print axioms JsProof.Test262.TargetSuper.verified
#print axioms JsProof.Test262.TargetSuper.Pass.replay
