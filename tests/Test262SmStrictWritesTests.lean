import Test262SmStrictWrites
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictWrites.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('var o=obj();o.all=7;o.all',returns(7),returns(7)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=obj();delete o.all',returns(true),returns(true)),true);function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('var o=obj();o.nowrite=7;o.nowrite',returns(6),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=obj();delete o.nowrite',returns(true),returns(true)),true);function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('var o=obj();o.noconfig=7;o.noconfig',returns(7),returns(7)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=obj();delete o.noconfig',returns(false),raisesException(TypeError)),true);function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('var o=obj();o.noble=7;o.noble',returns(4),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=obj();delete o.noble',returns(false),raisesException(TypeError)),true);function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('obj().nowrite--',returns(6),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('--obj().nowrite',returns(5),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('obj().nowrite++',returns(6),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('++obj().nowrite',returns(7),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('var a=arr();a[0]=7;a[0]',returns(7),returns(7)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();delete a[0]',returns(true),returns(true)),true);function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('var a=arr();a[1]=7;a[1]',returns(6),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();delete a[1]',returns(true),returns(true)),true);function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('var a=arr();a[2]=7;a[2]',returns(7),returns(7)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();delete a[2]',returns(false),raisesException(TypeError)),true);function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('var a=arr();a[3]=7;a[3]',returns(4),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();delete a[3]',returns(false),raisesException(TypeError)),true);function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('arr()[1]--',returns(6),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('--arr()[1]',returns(5),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('arr()[1]++',returns(6),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('++arr()[1]',returns(7),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function str(){return new String(\"salt\");}assert.sameValue(testLenientAndStrict('var s=str();s.length=2;s.length',returns(4),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function str(){return new String(\"salt\");}assert.sameValue(testLenientAndStrict('var s=str();delete s.length',returns(false),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('\"salt\".length=2',returns(2),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('delete \"salt\".length',returns(false),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('\"salt\"[2]=4',returns(4),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('delete \"salt\"[0]',returns(false),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('\"salt\"[4]=4',returns(4),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function str(){return new String(\"salt\");}assert.sameValue(testLenientAndStrict('var s=str();s.length=2;s.length',returns(2),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('obj().nowrite++',returns(7),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('--arr()[1]',returns(6),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('obj().nowrite\\n++',returns(6),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('arr()[3]++',returns(4),returns(5)),true);" = some false := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"noconfig\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('var o=obj();o.nowrite=8;o.all',returns(6),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function arr(){return Object.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('var a=arr();a[2]=0;a[2]',returns(9),returns(9)),true);" = some false := by kernel_rfl
example : inspect "function str(){return new String(\"salt\");}function str(){return new String(\"salt\");}assert.sameValue(testLenientAndStrict('var s=str();s.length=2;s.length',returns(4),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function arr(){return\nObject.defineProperties([3,6,9,4],{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});}assert.sameValue(testLenientAndStrict('++arr()[1]',returns(7),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function obj(){var o={all:3,nowrite:6,noconfig:9,noble:4};Object.defineProperty(o,\"nowrite\",{writable:false});Object.defineProperty(o,\"all\",{configurable:false});Object.defineProperty(o,\"noble\",{writable:false,configurable:false});return o;}assert.sameValue(testLenientAndStrict('var o=obj();o.all=7;o.all',returns(7),returns(7)),true);" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var s=str();s.length=2;s.length',returns(4),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function str(){return new String(\"salt\");}assert.sameValue(testLenientAndStrict('var s=str();s.length=2;s.length',returns(4),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('str().length--',returns(4),raisesException(TypeError)),true);" = some true := by kernel_rfl

end JsProof.Test262.SmStrictWrites.Tests

#print axioms JsProof.Test262.SmStrictBehavior.Model
#print axioms JsProof.Test262.SmStrictBehavior.State
#print axioms JsProof.Test262.SmStrictBehavior.result
#print axioms JsProof.Test262.SmStrictBehavior.after
#print axioms JsProof.Test262.SmStrictBehavior.Model.engine
#print axioms JsProof.Test262.SmStrictBehavior.Delivered
#print axioms JsProof.Test262.SmStrictBehavior.transfers
#print axioms JsProof.Test262.SmStrictBehavior.Model.probe
#print axioms JsProof.Test262.SmStrictBehavior.Model.Checked
#print axioms JsProof.Test262.SmStrictBehavior.Model.correct
#print axioms JsProof.Test262.SmStrictBehavior.Model.accepted
#print axioms JsProof.Test262.SmStrictWrites.Table
#print axioms JsProof.Test262.SmStrictWrites.Factory
#print axioms JsProof.Test262.SmStrictWrites.Factory.localName
#print axioms JsProof.Test262.SmStrictWrites.Env
#print axioms JsProof.Test262.SmStrictWrites.lookup
#print axioms JsProof.Test262.SmStrictWrites.Program
#print axioms JsProof.Test262.SmStrictWrites.lex
#print axioms JsProof.Test262.SmStrictWrites.piece
#print axioms JsProof.Test262.SmStrictWrites.scheme
#print axioms JsProof.Test262.SmStrictWrites.field
#print axioms JsProof.Test262.SmStrictWrites.closing
#print axioms JsProof.Test262.SmStrictWrites.define
#print axioms JsProof.Test262.SmStrictWrites.objectFactory
#print axioms JsProof.Test262.SmStrictWrites.enter
#print axioms JsProof.Test262.SmStrictWrites.arrayFactory
#print axioms JsProof.Test262.SmStrictWrites.stringFactory
#print axioms JsProof.Test262.SmStrictWrites.factory
#print axioms JsProof.Test262.SmStrictWrites.scriptRows
#print axioms JsProof.Test262.SmStrictWrites.parse
#print axioms JsProof.Test262.SmStrictWrites.Base
#print axioms JsProof.Test262.SmStrictWrites.Slot
#print axioms JsProof.Test262.SmStrictWrites.Slot.raw
#print axioms JsProof.Test262.SmStrictWrites.owns
#print axioms JsProof.Test262.SmStrictWrites.slot
#print axioms JsProof.Test262.SmStrictWrites.Kind
#print axioms JsProof.Test262.SmStrictWrites.Query
#print axioms JsProof.Test262.SmStrictWrites.finishCode
#print axioms JsProof.Test262.SmStrictWrites.call
#print axioms JsProof.Test262.SmStrictWrites.action
#print axioms JsProof.Test262.SmStrictWrites.localCode
#print axioms JsProof.Test262.SmStrictWrites.primitive
#print axioms JsProof.Test262.SmStrictWrites.update
#print axioms JsProof.Test262.SmStrictWrites.shape
#print axioms JsProof.Test262.SmStrictWrites.Store
#print axioms JsProof.Test262.SmStrictWrites.root
#print axioms JsProof.Test262.SmStrictWrites.proto
#print axioms JsProof.Test262.SmStrictWrites.receiver
#print axioms JsProof.Test262.SmStrictWrites.bag
#print axioms JsProof.Test262.SmStrictWrites.calls
#print axioms JsProof.Test262.SmStrictWrites.hooks
#print axioms JsProof.Test262.SmStrictWrites.prop
#print axioms JsProof.Test262.SmStrictWrites.target
#print axioms JsProof.Test262.SmStrictWrites.world
#print axioms JsProof.Test262.SmStrictWrites.defineOne
#print axioms JsProof.Test262.SmStrictWrites.Defined
#print axioms JsProof.Test262.SmStrictWrites.defined
#print axioms JsProof.Test262.SmStrictWrites.ordinary
#print axioms JsProof.Test262.SmStrictWrites.ordinary_done
#print axioms JsProof.Test262.SmStrictWrites.install
#print axioms JsProof.Test262.SmStrictWrites.Installed
#print axioms JsProof.Test262.SmStrictWrites.installed_iff
#print axioms JsProof.Test262.SmStrictWrites.array
#print axioms JsProof.Test262.SmStrictWrites.array_done
#print axioms JsProof.Test262.SmStrictWrites.realm
#print axioms JsProof.Test262.SmStrictWrites.stringWorld
#print axioms JsProof.Test262.SmStrictWrites.wrapper
#print axioms JsProof.Test262.SmStrictWrites.build
#print axioms JsProof.Test262.SmStrictWrites.wrapped
#print axioms JsProof.Test262.SmStrictWrites.Base.value
#print axioms JsProof.Test262.SmStrictWrites.convert
#print axioms JsProof.Test262.SmStrictWrites.props
#print axioms JsProof.Test262.SmStrictWrites.numericKey
#print axioms JsProof.Test262.SmStrictWrites.objectFor
#print axioms JsProof.Test262.SmStrictWrites.inside
#print axioms JsProof.Test262.SmStrictWrites.member
#print axioms JsProof.Test262.SmStrictWrites.own
#print axioms JsProof.Test262.SmStrictWrites.exotic
#print axioms JsProof.Test262.SmStrictWrites.conversion
#print axioms JsProof.Test262.SmStrictWrites.arithmetic
#print axioms JsProof.Test262.SmStrictWrites.deletion
#print axioms JsProof.Test262.SmStrictWrites.pureExpr
#print axioms JsProof.Test262.SmStrictWrites.Query.operand
#print axioms JsProof.Test262.SmStrictWrites.Query.assign
#print axioms JsProof.Test262.SmStrictWrites.Query.updating
#print axioms JsProof.Test262.SmStrictWrites.Query.read
#print axioms JsProof.Test262.SmStrictWrites.follow
#print axioms JsProof.Test262.SmStrictWrites.Follows
#print axioms JsProof.Test262.SmStrictWrites.follow_iff
#print axioms JsProof.Test262.SmStrictWrites.run
#print axioms JsProof.Test262.SmStrictWrites.Executes
#print axioms JsProof.Test262.SmStrictWrites.run_iff
#print axioms JsProof.Test262.SmStrictWrites.rejection
#print axioms JsProof.Test262.SmStrictWrites.no_readback
#print axioms JsProof.Test262.SmStrictWrites.returned
#print axioms JsProof.Test262.SmStrictWrites.Snapshot
#print axioms JsProof.Test262.SmStrictWrites.report
#print axioms JsProof.Test262.SmStrictWrites.changed
#print axioms JsProof.Test262.SmStrictWrites.predict
#print axioms JsProof.Test262.SmStrictWrites.silent
#print axioms JsProof.Test262.SmStrictWrites.denied_update
#print axioms JsProof.Test262.SmStrictWrites.undeletable
#print axioms JsProof.Test262.SmStrictWrites.matchesImage
#print axioms JsProof.Test262.SmStrictWrites.Image
#print axioms JsProof.Test262.SmStrictWrites.image
#print axioms JsProof.Test262.SmStrictWrites.execute
#print axioms JsProof.Test262.SmStrictWrites.execution
#print axioms JsProof.Test262.SmStrictWrites.model
#print axioms JsProof.Test262.SmStrictWrites.approved
#print axioms JsProof.Test262.SmStrictWrites.Runs
#print axioms JsProof.Test262.SmStrictWrites.approved_iff
#print axioms JsProof.Test262.SmStrictWrites.Checked
#print axioms JsProof.Test262.SmStrictWrites.checked
#print axioms JsProof.Test262.SmStrictWrites.effects
#print axioms JsProof.Test262.SmStrictWrites.Pass
#print axioms JsProof.Test262.SmStrictWrites.verified
#print axioms JsProof.Test262.SmStrictWrites.Pass.replay
