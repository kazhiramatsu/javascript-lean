import Test262AsyncClassSuper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncClassSuper.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : invoke outer (.object 12) (.object 10) = none := by kernel_rfl
example : invoke outer (.object 15) self = none := by kernel_rfl
example : fromArgument [.scalar .null] = none := by kernel_rfl
example : (driver .parameter [35] [35]).run 1 = none := by kernel_rfl
example : (finished .body [34] [35]).data.reports = [[.testError 0]] := by kernel_rfl
example : ¬(driver .parameter [34] [35]).Passes :=
  fun h => (by decide : [34] ≠ [35]) (passes_iff.mp h)
example : inspect false "class Foo{async method(){};} var p=new Foo().method();assert(p instanceof Promise,'native');" = some true := by kernel_rfl
example : inspect true "class Foo{async method(){};} var p=new Foo().method();assert(p instanceof Promise,'native');" = some false := by kernel_rfl
example : inspect false "class Foo{async\nmethod(){};} var p=new Foo().method();assert(p instanceof Promise,'native');" = none := by kernel_rfl
example : inspect false "class Foo{async method(){};} var p=new Foo().method();assert(p instanceof Object,'native');" = none := by kernel_rfl
example : inspect false "class Foo{async method(){};} var p=new Foo().method();assert(p instanceof Promise,'native');p.then();" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = some true := by kernel_rfl
example : inspect false "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = some false := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'other');}} var child=new B();child.method().then($DONE,$DONE);" = some false := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=await this.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'parent');}} var child=new B();child.method(1).then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return/*\n*/\"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async\nmethod(){return \"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=await super.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);child;" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = some true := by kernel_rfl
example : inspect false "class A{async method(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = some false := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'other');}} var child=new B();child.method().then($DONE,$DONE);" = some false := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(x=this.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method(1).then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method().then($DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return/*\n*/\"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async\nmethod(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(await x,'parent');}} var child=new B();child.method().then($DONE,$DONE);child;" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(){var x=super.method();assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl
example : inspect true "class A{async method(){return \"parent\";}} class B extends A{async method(x=super.method()){assert.sameValue(x,'parent');}} var child=new B();child.method().then($DONE,$DONE);" = none := by kernel_rfl

end JsProof.Test262.AsyncClassSuper.Tests

#print axioms JsProof.Test262.AsyncClassSuper.basePromise
#print axioms JsProof.Test262.AsyncClassSuper.promiseCtor
#print axioms JsProof.Test262.AsyncClassSuper.method
#print axioms JsProof.Test262.AsyncClassSuper.routine
#print axioms JsProof.Test262.AsyncClassSuper.promise
#print axioms JsProof.Test262.AsyncClassSuper.ordinary
#print axioms JsProof.Test262.AsyncClassSuper.entry
#print axioms JsProof.Test262.AsyncClassSuper.realm
#print axioms JsProof.Test262.AsyncClassSuper.begin
#print axioms JsProof.Test262.AsyncClassSuper.reserved
#print axioms JsProof.Test262.AsyncClassSuper.prepare
#print axioms JsProof.Test262.AsyncClassSuper.layout
#print axioms JsProof.Test262.AsyncClassSuper.baseProto
#print axioms JsProof.Test262.AsyncClassSuper.parent
#print axioms JsProof.Test262.AsyncClassSuper.first
#print axioms JsProof.Test262.AsyncClassSuper.first_done
#print axioms JsProof.Test262.AsyncClassSuper.direct
#print axioms JsProof.Test262.AsyncClassSuper.object
#print axioms JsProof.Test262.AsyncClassSuper.returned
#print axioms JsProof.Test262.AsyncClassSuper.p
#print axioms JsProof.Test262.AsyncClassSuper.saved
#print axioms JsProof.Test262.AsyncClassSuper.native
#print axioms JsProof.Test262.AsyncClassSuper.frame
#print axioms JsProof.Test262.AsyncClassSuper.Direct
#print axioms JsProof.Test262.AsyncClassSuper.direct_done
#print axioms JsProof.Test262.AsyncClassSuper.base
#print axioms JsProof.Test262.AsyncClassSuper.declared
#print axioms JsProof.Test262.AsyncClassSuper.childProto
#print axioms JsProof.Test262.AsyncClassSuper.child
#print axioms JsProof.Test262.AsyncClassSuper.self
#print axioms JsProof.Test262.AsyncClassSuper.created
#print axioms JsProof.Test262.AsyncClassSuper.slot
#print axioms JsProof.Test262.AsyncClassSuper.assigned
#print axioms JsProof.Test262.AsyncClassSuper.outer
#print axioms JsProof.Test262.AsyncClassSuper.inner
#print axioms JsProof.Test262.AsyncClassSuper.chained
#print axioms JsProof.Test262.AsyncClassSuper.childFrame
#print axioms JsProof.Test262.AsyncClassSuper.parentFrame
#print axioms JsProof.Test262.AsyncClassSuper.Linked
#print axioms JsProof.Test262.AsyncClassSuper.linked
#print axioms JsProof.Test262.AsyncClassSuper.hooks
#print axioms JsProof.Test262.AsyncClassSuper.constant
#print axioms JsProof.Test262.AsyncClassSuper.pending
#print axioms JsProof.Test262.AsyncClassSuper.location
#print axioms JsProof.Test262.AsyncClassSuper.invoke
#print axioms JsProof.Test262.AsyncClassSuper.call_iff
#print axioms JsProof.Test262.AsyncClassSuper.Selected
#print axioms JsProof.Test262.AsyncClassSuper.selected
#print axioms JsProof.Test262.AsyncClassSuper.Phase
#print axioms JsProof.Test262.AsyncClassSuper.Task
#print axioms JsProof.Test262.AsyncClassSuper.State
#print axioms JsProof.Test262.AsyncClassSuper.Job
#print axioms JsProof.Test262.AsyncClassSuper.Data
#print axioms JsProof.Test262.AsyncClassSuper.World
#print axioms JsProof.Test262.AsyncClassSuper.Driver
#print axioms JsProof.Test262.AsyncClassSuper.Reply
#print axioms JsProof.Test262.AsyncClassSuper.undef
#print axioms JsProof.Test262.AsyncClassSuper.operand
#print axioms JsProof.Test262.AsyncClassSuper.string
#print axioms JsProof.Test262.AsyncClassSuper.success
#print axioms JsProof.Test262.AsyncClassSuper.failure
#print axioms JsProof.Test262.AsyncClassSuper.empty
#print axioms JsProof.Test262.AsyncClassSuper.fulfilled
#print axioms JsProof.Test262.AsyncClassSuper.suspended
#print axioms JsProof.Test262.AsyncClassSuper.fromArgument
#print axioms JsProof.Test262.AsyncClassSuper.awaited
#print axioms JsProof.Test262.AsyncClassSuper.before
#print axioms JsProof.Test262.AsyncClassSuper.check
#print axioms JsProof.Test262.AsyncClassSuper.useX
#print axioms JsProof.Test262.AsyncClassSuper.resume
#print axioms JsProof.Test262.AsyncClassSuper.done
#print axioms JsProof.Test262.AsyncClassSuper.payload
#print axioms JsProof.Test262.AsyncClassSuper.handle
#print axioms JsProof.Test262.AsyncClassSuper.accept
#print axioms JsProof.Test262.AsyncClassSuper.driver
#print axioms JsProof.Test262.AsyncClassSuper.parentFinished
#print axioms JsProof.Test262.AsyncClassSuper.listening
#print axioms JsProof.Test262.AsyncClassSuper.start
#print axioms JsProof.Test262.AsyncClassSuper.next
#print axioms JsProof.Test262.AsyncClassSuper.compared
#print axioms JsProof.Test262.AsyncClassSuper.finished
#print axioms JsProof.Test262.AsyncClassSuper.history
#print axioms JsProof.Test262.AsyncClassSuper.launched
#print axioms JsProof.Test262.AsyncClassSuper.first_job
#print axioms JsProof.Test262.AsyncClassSuper.checked
#print axioms JsProof.Test262.AsyncClassSuper.correct
#print axioms JsProof.Test262.AsyncClassSuper.wrong
#print axioms JsProof.Test262.AsyncClassSuper.on_parent
#print axioms JsProof.Test262.AsyncClassSuper.on_child
#print axioms JsProof.Test262.AsyncClassSuper.runs
#print axioms JsProof.Test262.AsyncClassSuper.completed
#print axioms JsProof.Test262.AsyncClassSuper.ready
#print axioms JsProof.Test262.AsyncClassSuper.differs
#print axioms JsProof.Test262.AsyncClassSuper.passes_iff
#print axioms JsProof.Test262.AsyncClassSuper.exact_budget
#print axioms JsProof.Test262.AsyncClassSuper.post
#print axioms JsProof.Test262.AsyncClassSuper.lex
#print axioms JsProof.Test262.AsyncClassSuper.Program
#print axioms JsProof.Test262.AsyncClassSuper.headMethod
#print axioms JsProof.Test262.AsyncClassSuper.assertion
#print axioms JsProof.Test262.AsyncClassSuper.callSuper
#print axioms JsProof.Test262.AsyncClassSuper.inherited
#print axioms JsProof.Test262.AsyncClassSuper.parse
#print axioms JsProof.Test262.AsyncClassSuper.one
#print axioms JsProof.Test262.AsyncClassSuper.Immediate
#print axioms JsProof.Test262.AsyncClassSuper.immediate
#print axioms JsProof.Test262.AsyncClassSuper.approved
#print axioms JsProof.Test262.AsyncClassSuper.checked_iff
#print axioms JsProof.Test262.AsyncClassSuper.Settled
#print axioms JsProof.Test262.AsyncClassSuper.settled
#print axioms JsProof.Test262.AsyncClassSuper.Effects
#print axioms JsProof.Test262.AsyncClassSuper.Observed
#print axioms JsProof.Test262.AsyncClassSuper.evaluated
#print axioms JsProof.Test262.AsyncClassSuper.Pass
#print axioms JsProof.Test262.AsyncClassSuper.verified
#print axioms JsProof.Test262.AsyncClassSuper.Pass.replay
