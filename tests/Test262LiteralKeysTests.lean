import Test262LiteralKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralKeys.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def sloppy (s : String) (strict : Bool := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def key (expected : String) :=
  "var value='x'; var key={toString(){value='y';return 'p';}};var obj={[key]:value};" ++
  "assert.sameValue(obj.p,'" ++ expected ++ "');"

theorem changed : test (key "y") = true := by kernel_rfl
theorem stale : test (key "x") = false := by kernel_rfl

def sequence (want : String) :=
  "var counter=4;var o={[++counter]:++counter,}\nvar keys=Object.getOwnPropertyNames(o);" ++
  "assert.sameValue(keys.length,1);assert.sameValue(keys[0],'5');assert.sameValue(o[keys[0]]," ++
  want ++ ");"

theorem counting : test (sequence "6") = true := by kernel_rfl

def pair : String :=
  "var yieldSet,obj,iter; function*g(){obj={get [yield](){return 'x';}," ++
  "set [yield](param){yieldSet=param;}};} iter=g(); iter.next(); iter.next('first');" ++
  "iter.next('second'); assert.sameValue(obj.first,'x');obj.second='q';assert.sameValue(yieldSet,'q');"

theorem pictured : test pair = true := by kernel_rfl

theorem counting_stale : test (sequence "4") = false := by kernel_rfl
theorem extra_effect : test (sequence "6" ++ "f();") = false := by kernel_rfl

def delayed (x : String) :=
  "var obj=null;var yield='before';var iter=(function*(){obj={*[yield](){}};})();" ++
  "iter.next();assert.sameValue(obj,null);iter.next('after');" ++
  "assert(!Object.prototype.hasOwnProperty.call(obj,'before'));" ++
  "assert(Object.prototype.hasOwnProperty.call(obj,'" ++ x ++ "'));"

theorem supplied_later : sloppy (delayed "after") = true := by kernel_rfl
theorem not_outer : sloppy (delayed "before") = false := by kernel_rfl
theorem not_strict : sloppy (delayed "after") true = false := by kernel_rfl
theorem no_line_throw : test ("assert.throws(Test262Error,function(){" ++
    "({[(function(){throw\n new Test262Error();}())]() {}});});") = false := by kernel_rfl

theorem getter_setter : test ("var yield = 'y';var yieldSet;var obj={" ++
    "get [yield](){return 'a';}, set [yield](param){yieldSet=param;}};" ++
    "assert.sameValue(obj.y,'a');obj.y='b';assert.sameValue(yieldSet,'b');") = false := by kernel_rfl


end JsProof.Test262.LiteralKeys.Tests

#print axioms JsProof.Test262.LiteralKeys.V
#print axioms JsProof.Test262.LiteralKeys.Tokens
#print axioms JsProof.Test262.LiteralKeys.lex
#print axioms JsProof.Test262.LiteralKeys.Reading
#print axioms JsProof.Test262.LiteralKeys.Program
#print axioms JsProof.Test262.LiteralKeys.looseOnly
#print axioms JsProof.Test262.LiteralKeys.Action
#print axioms JsProof.Test262.LiteralKeys.Event
#print axioms JsProof.Test262.LiteralKeys.State
#print axioms JsProof.Test262.LiteralKeys.Store
#print axioms JsProof.Test262.LiteralKeys.testErrorProto
#print axioms JsProof.Test262.LiteralKeys.initial
#print axioms JsProof.Test262.LiteralKeys.log
#print axioms JsProof.Test262.LiteralKeys.text
#print axioms JsProof.Test262.LiteralKeys.Source
#print axioms JsProof.Test262.LiteralKeys.Entry
#print axioms JsProof.Test262.LiteralKeys.Instr
#print axioms JsProof.Test262.LiteralKeys.install
#print axioms JsProof.Test262.LiteralKeys.closure
#print axioms JsProof.Test262.LiteralKeys.assign
#print axioms JsProof.Test262.LiteralKeys.effect
#print axioms JsProof.Test262.LiteralKeys.converted
#print axioms JsProof.Test262.LiteralKeys.invalid
#print axioms JsProof.Test262.LiteralKeys.calls
#print axioms JsProof.Test262.LiteralKeys.call_ok
#print axioms JsProof.Test262.LiteralKeys.ops
#print axioms JsProof.Test262.LiteralKeys.coerce
#print axioms JsProof.Test262.LiteralKeys.coerce_sound
#print axioms JsProof.Test262.LiteralKeys.bump
#print axioms JsProof.Test262.LiteralKeys.incremented
#print axioms JsProof.Test262.LiteralKeys.nameOf
#print axioms JsProof.Test262.LiteralKeys.failure
#print axioms JsProof.Test262.LiteralKeys.evaluate
#print axioms JsProof.Test262.LiteralKeys.data
#print axioms JsProof.Test262.LiteralKeys.define
#print axioms JsProof.Test262.LiteralKeys.property
#print axioms JsProof.Test262.LiteralKeys.property_iff
#print axioms JsProof.Test262.LiteralKeys.supplied
#print axioms JsProof.Test262.LiteralKeys.raised
#print axioms JsProof.Test262.LiteralKeys.counter_order
#print axioms JsProof.Test262.LiteralKeys.Pause
#print axioms JsProof.Test262.LiteralKeys.Stop
#print axioms JsProof.Test262.LiteralKeys.publish
#print axioms JsProof.Test262.LiteralKeys.finish
#print axioms JsProof.Test262.LiteralKeys.suspend
#print axioms JsProof.Test262.LiteralKeys.scan
#print axioms JsProof.Test262.LiteralKeys.Scans
#print axioms JsProof.Test262.LiteralKeys.scan_iff
#print axioms JsProof.Test262.LiteralKeys.throw_stops
#print axioms JsProof.Test262.LiteralKeys.key_pending
#print axioms JsProof.Test262.LiteralKeys.start
#print axioms JsProof.Test262.LiteralKeys.resume
#print axioms JsProof.Test262.LiteralKeys.resumed_key
#print axioms JsProof.Test262.LiteralKeys.resumed_effect
#print axioms JsProof.Test262.LiteralKeys.Frame
#print axioms JsProof.Test262.LiteralKeys.Iterator
#print axioms JsProof.Test262.LiteralKeys.create
#print axioms JsProof.Test262.LiteralKeys.advance
#print axioms JsProof.Test262.LiteralKeys.first_ignores_input
#print axioms JsProof.Test262.LiteralKeys.expose
#print axioms JsProof.Test262.LiteralKeys.answer
#print axioms JsProof.Test262.LiteralKeys.invoke
#print axioms JsProof.Test262.LiteralKeys.invoked
#print axioms JsProof.Test262.LiteralKeys.next
#print axioms JsProof.Test262.LiteralKeys.projected
#print axioms JsProof.Test262.LiteralKeys.Result
#print axioms JsProof.Test262.LiteralKeys.stored
#print axioms JsProof.Test262.LiteralKeys.exposeNow
#print axioms JsProof.Test262.LiteralKeys.getter
#print axioms JsProof.Test262.LiteralKeys.setter
#print axioms JsProof.Test262.LiteralKeys.read_receiver
#print axioms JsProof.Test262.LiteralKeys.write_receiver
#print axioms JsProof.Test262.LiteralKeys.has
#print axioms JsProof.Test262.LiteralKeys.accessSupply
#print axioms JsProof.Test262.LiteralKeys.accessor
#print axioms JsProof.Test262.LiteralKeys.own
#print axioms JsProof.Test262.LiteralKeys.binding
#print axioms JsProof.Test262.LiteralKeys.viaYield
#print axioms JsProof.Test262.LiteralKeys.expression
#print axioms JsProof.Test262.LiteralKeys.raisedHere
#print axioms JsProof.Test262.LiteralKeys.error_identity
#print axioms JsProof.Test262.LiteralKeys.counters
#print axioms JsProof.Test262.LiteralKeys.built_in_order
#print axioms JsProof.Test262.LiteralKeys.slots
#print axioms JsProof.Test262.LiteralKeys.slots_length
#print axioms JsProof.Test262.LiteralKeys.ordered
#print axioms JsProof.Test262.LiteralKeys.convertedKey
#print axioms JsProof.Test262.LiteralKeys.converted_later
#print axioms JsProof.Test262.LiteralKeys.Read.string
#print axioms JsProof.Test262.LiteralKeys.Read.textEnd
#print axioms JsProof.Test262.LiteralKeys.Read.request
#print axioms JsProof.Test262.LiteralKeys.Read.send
#print axioms JsProof.Test262.LiteralKeys.Read.method
#print axioms JsProof.Test262.LiteralKeys.Read.own
#print axioms JsProof.Test262.LiteralKeys.Read.resumed
#print axioms JsProof.Test262.LiteralKeys.Read.pair
#print axioms JsProof.Test262.LiteralKeys.Read.usePair
#print axioms JsProof.Test262.LiteralKeys.Read.accessorGen
#print axioms JsProof.Test262.LiteralKeys.Read.bound
#print axioms JsProof.Test262.LiteralKeys.Read.noLine
#print axioms JsProof.Test262.LiteralKeys.Read.abrupt
#print axioms JsProof.Test262.LiteralKeys.Read.observed
#print axioms JsProof.Test262.LiteralKeys.Read.yielding
#print axioms JsProof.Test262.LiteralKeys.Read.hasKey
#print axioms JsProof.Test262.LiteralKeys.Read.forBody
#print axioms JsProof.Test262.LiteralKeys.Read.endBody
#print axioms JsProof.Test262.LiteralKeys.Read.hasKeys
#print axioms JsProof.Test262.LiteralKeys.Read.converted
#print axioms JsProof.Test262.LiteralKeys.Read.separator
#print axioms JsProof.Test262.LiteralKeys.Read.fields
#print axioms JsProof.Test262.LiteralKeys.Read.index
#print axioms JsProof.Test262.LiteralKeys.Read.observations
#print axioms JsProof.Test262.LiteralKeys.Read.counter
#print axioms JsProof.Test262.LiteralKeys.parse
#print axioms JsProof.Test262.LiteralKeys.execute
#print axioms JsProof.Test262.LiteralKeys.allowed
#print axioms JsProof.Test262.LiteralKeys.safe
#print axioms JsProof.Test262.LiteralKeys.run
#print axioms JsProof.Test262.LiteralKeys.Runs
#print axioms JsProof.Test262.LiteralKeys.run_iff
#print axioms JsProof.Test262.LiteralKeys.succeeds
#print axioms JsProof.Test262.LiteralKeys.check
#print axioms JsProof.Test262.LiteralKeys.Effects
#print axioms JsProof.Test262.LiteralKeys.succeeds_iff
#print axioms JsProof.Test262.LiteralKeys.check_iff
#print axioms JsProof.Test262.LiteralKeys.Pass
#print axioms JsProof.Test262.LiteralKeys.pass_both
#print axioms JsProof.Test262.LiteralKeys.pass_sloppy
#print axioms JsProof.Test262.LiteralKeys.replay
#print axioms JsProof.Test262.LiteralKeys.strict_rejected
#print axioms JsProof.Test262.LiteralKeys.body_string
#print axioms JsProof.Test262.LiteralKeys.Tests.changed
#print axioms JsProof.Test262.LiteralKeys.Tests.stale
#print axioms JsProof.Test262.LiteralKeys.Tests.counting
#print axioms JsProof.Test262.LiteralKeys.Tests.pictured
#print axioms JsProof.Test262.LiteralKeys.Tests.counting_stale
#print axioms JsProof.Test262.LiteralKeys.Tests.extra_effect
#print axioms JsProof.Test262.LiteralKeys.Tests.supplied_later
#print axioms JsProof.Test262.LiteralKeys.Tests.not_outer
#print axioms JsProof.Test262.LiteralKeys.Tests.not_strict
#print axioms JsProof.Test262.LiteralKeys.Tests.no_line_throw
#print axioms JsProof.Test262.LiteralKeys.Tests.getter_setter
