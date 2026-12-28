import Test262LiteralSuper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralSuper.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem inherited : test ("var proto={_x:12,set x(v){return this._x=v;}};" ++
    "var object={set x(v){super.x=v;}};Object.setPrototypeOf(object,proto);" ++
    "assert.sameValue(object.x=23,23);assert.sameValue(object._x,23);" ++
    "assert.sameValue(Object.getPrototypeOf(object)._x,12);") = true := by kernel_rfl
theorem readNum : check (.getX 7 [65] [65,55] 7 7) = true := by kernel_rfl
theorem wrong : check (.setX 12 23 23 12 23) = false := by kernel_rfl

theorem computed : check (.call [97] 1 [97,49] 2 [97,50] 3 [97,51]) = true := by kernel_rfl
theorem yields : check (.yieldCall 17 17 [] []) = true := by kernel_rfl
theorem returned : check (.shadow true true) = true := by kernel_rfl
theorem readAfter : check (.shadow true false) = true := by kernel_rfl
theorem masked : test ("var obj={method(){return obj.toString;}};obj.toString=null;" ++
  "assert.sameValue(obj.method(),Object.prototype.toString);") = false := by kernel_rfl
theorem missingNext : test ("var obj={*foo(){return super.toString;}};obj.toString=null;" ++
  "assert.sameValue(obj.foo(),Object.prototype.toString);") = false := by kernel_rfl
theorem wrongKey : test ("var obj={method(){return super.x;}};obj.toString=null;" ++
  "assert.sameValue(obj.method(),Object.prototype.toString);") = false := by kernel_rfl
theorem ordinary : check (.shadow false true) = true := by kernel_rfl

end JsProof.Test262.LiteralSuper.Tests

#print axioms JsProof.Test262.LiteralSuper.V
#print axioms JsProof.Test262.LiteralSuper.Base
#print axioms JsProof.Test262.LiteralSuper.Operation
#print axioms JsProof.Test262.LiteralSuper.Target
#print axioms JsProof.Test262.LiteralSuper.Body
#print axioms JsProof.Test262.LiteralSuper.Event
#print axioms JsProof.Test262.LiteralSuper.Memory
#print axioms JsProof.Test262.LiteralSuper.Store
#print axioms JsProof.Test262.LiteralSuper.builtin
#print axioms JsProof.Test262.LiteralSuper.initial
#print axioms JsProof.Test262.LiteralSuper.log
#print axioms JsProof.Test262.LiteralSuper.install
#print axioms JsProof.Test262.LiteralSuper.installed
#print axioms JsProof.Test262.LiteralSuper.connect
#print axioms JsProof.Test262.LiteralSuper.changed
#print axioms JsProof.Test262.LiteralSuper.current
#print axioms JsProof.Test262.LiteralSuper.still_bound
#print axioms JsProof.Test262.LiteralSuper.invalid
#print axioms JsProof.Test262.LiteralSuper.noCalls
#print axioms JsProof.Test262.LiteralSuper.plain
#print axioms JsProof.Test262.LiteralSuper.assign
#print axioms JsProof.Test262.LiteralSuper.plain_read
#print axioms JsProof.Test262.LiteralSuper.written
#print axioms JsProof.Test262.LiteralSuper.concat
#print axioms JsProof.Test262.LiteralSuper.numeric
#print axioms JsProof.Test262.LiteralSuper.base
#print axioms JsProof.Test262.LiteralSuper.parent
#print axioms JsProof.Test262.LiteralSuper.original
#print axioms JsProof.Test262.LiteralSuper.calls
#print axioms JsProof.Test262.LiteralSuper.actual
#print axioms JsProof.Test262.LiteralSuper.hooks
#print axioms JsProof.Test262.LiteralSuper.constant
#print axioms JsProof.Test262.LiteralSuper.dispatch
#print axioms JsProof.Test262.LiteralSuper.superCall
#print axioms JsProof.Test262.LiteralSuper.superRead
#print axioms JsProof.Test262.LiteralSuper.superWrite
#print axioms JsProof.Test262.LiteralSuper.resolved
#print axioms JsProof.Test262.LiteralSuper.lookup
#print axioms JsProof.Test262.LiteralSuper.receiver
#print axioms JsProof.Test262.LiteralSuper.after_change
#print axioms JsProof.Test262.LiteralSuper.assigned
#print axioms JsProof.Test262.LiteralSuper.shadow
#print axioms JsProof.Test262.LiteralSuper.perform
#print axioms JsProof.Test262.LiteralSuper.Frame
#print axioms JsProof.Test262.LiteralSuper.frame
#print axioms JsProof.Test262.LiteralSuper.framed
#print axioms JsProof.Test262.LiteralSuper.Frame.read
#print axioms JsProof.Test262.LiteralSuper.enter
#print axioms JsProof.Test262.LiteralSuper.execute
#print axioms JsProof.Test262.LiteralSuper.by_parameter
#print axioms JsProof.Test262.LiteralSuper.by_body
#print axioms JsProof.Test262.LiteralSuper.pause
#print axioms JsProof.Test262.LiteralSuper.resume
#print axioms JsProof.Test262.LiteralSuper.resumed
#print axioms JsProof.Test262.LiteralSuper.runFrame
#print axioms JsProof.Test262.LiteralSuper.invoke
#print axioms JsProof.Test262.LiteralSuper.earlier
#print axioms JsProof.Test262.LiteralSuper.later
#print axioms JsProof.Test262.LiteralSuper.Pair
#print axioms JsProof.Test262.LiteralSuper.Layout
#print axioms JsProof.Test262.LiteralSuper.prepareSlot
#print axioms JsProof.Test262.LiteralSuper.setup
#print axioms JsProof.Test262.LiteralSuper.build
#print axioms JsProof.Test262.LiteralSuper.prepared
#print axioms JsProof.Test262.LiteralSuper.callChild
#print axioms JsProof.Test262.LiteralSuper.callParent
#print axioms JsProof.Test262.LiteralSuper.active
#print axioms JsProof.Test262.LiteralSuper.access
#print axioms JsProof.Test262.LiteralSuper.readX
#print axioms JsProof.Test262.LiteralSuper.writeX
#print axioms JsProof.Test262.LiteralSuper.accessor_set
#print axioms JsProof.Test262.LiteralSuper.accessor_get
#print axioms JsProof.Test262.LiteralSuper.Tokens
#print axioms JsProof.Test262.LiteralSuper.lex
#print axioms JsProof.Test262.LiteralSuper.Program
#print axioms JsProof.Test262.LiteralSuper.Read.shadow
#print axioms JsProof.Test262.LiteralSuper.Read.object
#print axioms JsProof.Test262.LiteralSuper.Read.link
#print axioms JsProof.Test262.LiteralSuper.Read.base
#print axioms JsProof.Test262.LiteralSuper.Read.checkedText
#print axioms JsProof.Test262.LiteralSuper.Read.slots
#print axioms JsProof.Test262.LiteralSuper.Read.getter
#print axioms JsProof.Test262.LiteralSuper.Read.setter
#print axioms JsProof.Test262.LiteralSuper.Read.yielded
#print axioms JsProof.Test262.LiteralSuper.Read.assertion
#print axioms JsProof.Test262.LiteralSuper.Read.methods
#print axioms JsProof.Test262.LiteralSuper.Read.pair
#print axioms JsProof.Test262.LiteralSuper.parse
#print axioms JsProof.Test262.LiteralSuper.describe
#print axioms JsProof.Test262.LiteralSuper.inspect
#print axioms JsProof.Test262.LiteralSuper.inspected
#print axioms JsProof.Test262.LiteralSuper.Reading
#print axioms JsProof.Test262.LiteralSuper.shadowCase
#print axioms JsProof.Test262.LiteralSuper.yielded
#print axioms JsProof.Test262.LiteralSuper.property
#print axioms JsProof.Test262.LiteralSuper.methods
#print axioms JsProof.Test262.LiteralSuper.evaluate
#print axioms JsProof.Test262.LiteralSuper.Seen
#print axioms JsProof.Test262.LiteralSuper.Event.kind
#print axioms JsProof.Test262.LiteralSuper.order
#print axioms JsProof.Test262.LiteralSuper.succeeds
#print axioms JsProof.Test262.LiteralSuper.Runs
#print axioms JsProof.Test262.LiteralSuper.succeeds_iff
#print axioms JsProof.Test262.LiteralSuper.check
#print axioms JsProof.Test262.LiteralSuper.Effects
#print axioms JsProof.Test262.LiteralSuper.check_iff
#print axioms JsProof.Test262.LiteralSuper.Pass
#print axioms JsProof.Test262.LiteralSuper.pass_both
#print axioms JsProof.Test262.LiteralSuper.replay
#print axioms JsProof.Test262.LiteralSuper.Pass.behavior
#print axioms JsProof.Test262.LiteralSuper.different
#print axioms JsProof.Test262.LiteralSuper.Tests.inherited
#print axioms JsProof.Test262.LiteralSuper.Tests.readNum
#print axioms JsProof.Test262.LiteralSuper.Tests.wrong
#print axioms JsProof.Test262.LiteralSuper.Tests.computed
#print axioms JsProof.Test262.LiteralSuper.Tests.yields
#print axioms JsProof.Test262.LiteralSuper.Tests.returned
#print axioms JsProof.Test262.LiteralSuper.Tests.readAfter
#print axioms JsProof.Test262.LiteralSuper.Tests.masked
#print axioms JsProof.Test262.LiteralSuper.Tests.missingNext
#print axioms JsProof.Test262.LiteralSuper.Tests.wrongKey
#print axioms JsProof.Test262.LiteralSuper.Tests.ordinary
