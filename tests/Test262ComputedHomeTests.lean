import Test262ComputedHome
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedHome.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

theorem resolves :
    test "function ID(x){return x;} var proto={m(){return '!';}}; var object={get [ID(2)](){return 'g'+super.m();},['x'](){return 'z'+super.m();},}; Object.setPrototypeOf(object,proto);assert.sameValue(object[2],'g!','getter');assert.sameValue(object.x(),'z!','method');" = true := by kernel_rfl

theorem updates :
    test "function ID(x){return x;}var value;var proto={m(name,v){value=name+'~'+v;}};var object={set ['k'](v){super.m('go',v);},}; Object.setPrototypeOf(object,proto);object.k=42;assert.sameValue(value,'go~42','cell');" = true := by kernel_rfl

theorem wrongCell :
    test "function ID(x){return x;}var value;var proto={m(name,v){value=name+'~'+v;}};var object={set ['k'](v){super.m('go',v);},}; Object.setPrototypeOf(object,proto);object.k=42;assert.sameValue(value,'go~41','cell');" = false := by kernel_rfl

theorem wrongPrototype :
    test "function ID(x){return x;}var value;var proto={m(name,v){value=name+'~'+v;}};var object={set ['k'](v){super.m('go',v);},}; Object.setPrototypeOf(proto,object);object.k=42;assert.sameValue(value,'go~42','cell');" = false := by kernel_rfl

theorem wrongArgument :
    test "function ID(x){return x;}var value;var proto={m(name,v){value=name+'~'+v;}};var object={set ['k'](v){super.m('go',name);},}; Object.setPrototypeOf(object,proto);object.k=42;assert.sameValue(value,'go~42','cell');" = false := by kernel_rfl

theorem notCalled :
    test "function ID(x){return x;} var proto={m(){return '!';}}; var object={['x'](){return 'z'+super.m();},}; Object.setPrototypeOf(object,proto);assert.sameValue(object.x,'z!','no call');" = false := by kernel_rfl

theorem extraStatement :
    test "function ID(x){return x;}var value;var proto={m(name,v){value=name+'~'+v;}};var object={set ['k'](v){super.m('go',v);},}; Object.setPrototypeOf(object,proto);object.k=42;assert.sameValue(value,'go~42','cell');value=0;" = false := by kernel_rfl

theorem misplacedLine :
    test "function ID(x){return x;} var proto={m(){return '!';}}; var object={get ['x'](){return\n'z'+super.m();},}; Object.setPrototypeOf(object,proto);assert.sameValue(object.x,'z!','asi');" = false := by kernel_rfl


end JsProof.Test262.ComputedHome.Tests

#print axioms JsProof.Test262.ComputedHome.Tokens
#print axioms JsProof.Test262.ComputedHome.lex
#print axioms JsProof.Test262.ComputedHome.Parent
#print axioms JsProof.Test262.ComputedHome.Form
#print axioms JsProof.Test262.ComputedHome.Entry
#print axioms JsProof.Test262.ComputedHome.Probe
#print axioms JsProof.Test262.ComputedHome.Program
#print axioms JsProof.Test262.ComputedHome.Parent.mutates
#print axioms JsProof.Test262.ComputedHome.Read.parent
#print axioms JsProof.Test262.ComputedHome.Read.entry
#print axioms JsProof.Test262.ComputedHome.Read.entries
#print axioms JsProof.Test262.ComputedHome.Read.refer
#print axioms JsProof.Test262.ComputedHome.Read.assertion
#print axioms JsProof.Test262.ComputedHome.Read.probe
#print axioms JsProof.Test262.ComputedHome.Read.probes
#print axioms JsProof.Test262.ComputedHome.parse
#print axioms JsProof.Test262.ComputedHome.V
#print axioms JsProof.Test262.ComputedHome.methodName
#print axioms JsProof.Test262.ComputedHome.methodKey
#print axioms JsProof.Test262.ComputedHome.Event
#print axioms JsProof.Test262.ComputedHome.Code
#print axioms JsProof.Test262.ComputedHome.State
#print axioms JsProof.Test262.ComputedHome.Store
#print axioms JsProof.Test262.ComputedHome.allocate
#print axioms JsProof.Test262.ComputedHome.put
#print axioms JsProof.Test262.ComputedHome.install
#print axioms JsProof.Test262.ComputedHome.initial
#print axioms JsProof.Test262.ComputedHome.fresh
#print axioms JsProof.Test262.ComputedHome.objects
#print axioms JsProof.Test262.ComputedHome.bindPrototype
#print axioms JsProof.Test262.ComputedHome.modified
#print axioms JsProof.Test262.ComputedHome.active_parent
#print axioms JsProof.Test262.ComputedHome.text
#print axioms JsProof.Test262.ComputedHome.number
#print axioms JsProof.Test262.ComputedHome.constant
#print axioms JsProof.Test262.ComputedHome.invalid
#print axioms JsProof.Test262.ComputedHome.hooks
#print axioms JsProof.Test262.ComputedHome.args
#print axioms JsProof.Test262.ComputedHome.event
#print axioms JsProof.Test262.ComputedHome.record
#print axioms JsProof.Test262.ComputedHome.parent
#print axioms JsProof.Test262.ComputedHome.dispatch
#print axioms JsProof.Test262.ComputedHome.dynamic
#print axioms JsProof.Test262.ComputedHome.after_change
#print axioms JsProof.Test262.ComputedHome.read_call
#print axioms JsProof.Test262.ComputedHome.write_call
#print axioms JsProof.Test262.ComputedHome.child
#print axioms JsProof.Test262.ComputedHome.invokeBody
#print axioms JsProof.Test262.ComputedHome.Probe.actual
#print axioms JsProof.Test262.ComputedHome.oneCall
#print axioms JsProof.Test262.ComputedHome.oneCall_iff
#print axioms JsProof.Test262.ComputedHome.perform
#print axioms JsProof.Test262.ComputedHome.Observed
#print axioms JsProof.Test262.ComputedHome.perform_iff
#print axioms JsProof.Test262.ComputedHome.check
#print axioms JsProof.Test262.ComputedHome.Effects
#print axioms JsProof.Test262.ComputedHome.check_iff
#print axioms JsProof.Test262.ComputedHome.Effects.every
#print axioms JsProof.Test262.ComputedHome.call_count
#print axioms JsProof.Test262.ComputedHome.Pass
#print axioms JsProof.Test262.ComputedHome.pass_both
#print axioms JsProof.Test262.ComputedHome.replay
#print axioms JsProof.Test262.ComputedHome.Tests.resolves
#print axioms JsProof.Test262.ComputedHome.Tests.updates
#print axioms JsProof.Test262.ComputedHome.Tests.wrongCell
#print axioms JsProof.Test262.ComputedHome.Tests.wrongPrototype
#print axioms JsProof.Test262.ComputedHome.Tests.wrongArgument
#print axioms JsProof.Test262.ComputedHome.Tests.notCalled
#print axioms JsProof.Test262.ComputedHome.Tests.extraStatement
#print axioms JsProof.Test262.ComputedHome.Tests.misplacedLine
