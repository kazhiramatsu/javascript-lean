import Test262AtomicWaitGate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicWaitGate.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p




def view (shared big : Bool) :=
  let id := if big then "i64a" else "i32a"
  let cls := if big then "BigInt64Array" else "Int32Array"
  let ab := if shared then "SharedArrayBuffer" else "ArrayBuffer"
  "const " ++ id ++ "=new " ++ cls ++ "(new " ++ ab ++ "(" ++ cls ++ ".BYTES_PER_ELEMENT*4));"

def simple (gap := " ") :=
  "const poisoned={valueOf(){throw" ++ gap ++ "new Test262Error();}};"

def both :=
  "var poisonedValueOf={valueOf:function(){throw new Test262Error(" ++
  "'should not evaluate this code');}};" ++
  "const poisonedToPrimitive={[Symbol.toPrimitive](){throw new Test262Error(" ++
  "'passing a poisoned object using @@ToPrimitive');}};"

def banner := "assert.sameValue(typeof Atomics.waitAsync,'function'," ++
  "'The value of `typeof Atomics.waitAsync` is \"function\"');"

def probe (f arg : String) (msg := "") (arrow := "") :=
  let start := if arrow == "" then "function()" else arrow
  "assert.throws(" ++ f ++ "," ++ start ++ "{Atomics." ++ arg ++ ";}" ++ msg ++ ");"

def asError (args : String) (error := "Test262Error") :=
  probe error ("waitAsync(" ++ args ++ ")")
    (",'`Atomics.waitAsync(" ++ args ++ ")` throws a " ++ error ++ " exception'") "()=>"

def syncBad (arg : String) :=
  view true false ++ simple ++ probe "RangeError" ("wait(i32a," ++ arg ++ ",poisoned,0)")

example : test (syncBad "-7.999") true = true := by kernel_rfl
example : test (syncBad "- 7.999") = true := by kernel_rfl
example : test (syncBad "-7.9990") = false := by kernel_rfl
example : test (syncBad "-7 .999") = false := by kernel_rfl
example : test (syncBad "-7.999x") = false := by kernel_rfl
example : test (syncBad "4") = true := by kernel_rfl
example : test (syncBad "3") = false := by kernel_rfl
example : test (syncBad "-Infinity") = true := by kernel_rfl
example : test (syncBad "-0") = false := by kernel_rfl

example : test (view false true ++ simple ++ probe "TypeError"
  "wait(i64a,poisoned,poisoned,poisoned)") = true := by kernel_rfl
example : test (view false false ++ probe "TypeError"
  "wait(i32a,poisoned,poisoned,poisoned)") = false := by kernel_rfl
example : test (view false true ++ simple ++ probe "Test262Error"
  "notify(i64a,0,poisoned)") = true := by kernel_rfl
example : test (view false true ++ simple "\n" ++ probe "Test262Error"
  "notify(i64a,0,poisoned)") = false := by kernel_rfl
example : test (view true false ++ simple ++ probe "Test262Error"
  "notify(i32a,poisoned,poisoned)") = true := by kernel_rfl
example : test (view true false ++ probe "TypeError" "notify(i32a,0,Symbol())") = true :=
  by kernel_rfl
example : test (view true false ++ simple ++ probe "TypeError" "notify(i32a,0,Symbol())"
  "" "()\n=>") = false := by kernel_rfl

def zeroClaim := "assert.sameValue(Atomics.notify(i32a,0,1),0,'Atomics.notify(i32a, 0, 1) returns 0');"

example : test (view false false ++ zeroClaim) = true := by kernel_rfl
example : test (view true false ++ zeroClaim) = false := by kernel_rfl
example : test (view false true ++ zeroClaim) = false := by kernel_rfl
example : test (view true true ++ probe "TypeError" "wait(i64a,0,0n,0)") = false := by kernel_rfl
example : test (view false true ++ probe "TypeError" "wait(i64a,0,0n,0)") = true := by kernel_rfl
example : test (view true false ++ probe "RangeError" "notify(i32a,0,1)") = false := by kernel_rfl
example : test (view true false) = false := by kernel_rfl

def outer := "var buffer=new SharedArrayBuffer(1024); var i32a=new Int32Array(buffer);"

example : test (outer ++ both ++ probe "Test262Error" "wait(i32a,1,0,poisonedToPrimitive)") = true :=
  by kernel_rfl
example : test (outer ++ both ++ probe "TypeError" "wait(i32a,1,0,Symbol('foo'))") = true :=
  by kernel_rfl
example : test (banner ++ view true true ++ both ++
  asError "i64a, 0, 0n, poisonedToPrimitive" ++
  asError "i64a, 0, 0n, Symbol(\"foo\")" "TypeError") true = true := by kernel_rfl
example : test (banner ++ view true true ++ both ++
  asError "i64a, Symbol(\"1\"), poisonedValueOf, poisonedValueOf" "TypeError") = true :=
  by kernel_rfl
example : test (banner ++ view false true ++ asError "i64a, 0, 0n, 0" "TypeError") = true :=
  by kernel_rfl
example : test (banner ++ view false true ++ asError "i64a, 0, 0, 0" "TypeError") = false :=
  by kernel_rfl
example : test (banner ++ view true true ++ asError "i64a, 0, 0n, 0" "TypeError") = false :=
  by kernel_rfl
example : test (view true false ++ both ++ asError "i32a, 0, 0, poisonedValueOf") = false :=
  by kernel_rfl
example : test (banner ++ view false false ++ probe "TypeError"
  "waitAsync(i32a,0,0,0)" ",'fake'") = false := by kernel_rfl
example : test (banner ++ view true false ++ both ++ asError "i32a, 0, 0, poisonedValueOf" ++
  "more();") = false := by kernel_rfl

def similar (reason : String) :=
  "const poisonedValueOf={valueOf(){throw new Test262Error(" ++
  "'should not evaluate this code');}};const poisonedToPrimitive={" ++
  "[Symbol.toPrimitive](){throw new Test262Error('" ++ reason ++ "');}};"

def first := "i32a, poisonedToPrimitive, poisonedToPrimitive, poisonedToPrimitive"

example : test (banner ++ view true false ++ similar "should not evaluate this code" ++
  asError first) = true := by kernel_rfl
example : test (banner ++ view true false ++ similar "unknown" ++ asError first) = false :=
  by kernel_rfl
example : Poison.primitive.reason .sameMessage =
    some (GeneratorMeta.ascii "should not evaluate this code") := by kernel_rfl
example : Arg.events .sameMessage .index (.trap .primitive) =
    [.convert .index,.call .index .primitive [GeneratorMeta.ascii "number"]
      (some (GeneratorMeta.ascii "should not evaluate this code"))] := by kernel_rfl


end JsProof.Test262.AtomicWaitGate.Tests

#print axioms JsProof.Test262.AtomicWaitGate.Layout
#print axioms JsProof.Test262.AtomicWaitGate.Layout.fixed
#print axioms JsProof.Test262.AtomicWaitGate.Layout.target
#print axioms JsProof.Test262.AtomicWaitGate.layout
#print axioms JsProof.Test262.AtomicWaitGate.Poison
#print axioms JsProof.Test262.AtomicWaitGate.Declarations
#print axioms JsProof.Test262.AtomicWaitGate.Declarations.bound
#print axioms JsProof.Test262.AtomicWaitGate.Poison.name
#print axioms JsProof.Test262.AtomicWaitGate.Poison.args
#print axioms JsProof.Test262.AtomicWaitGate.Poison.reason
#print axioms JsProof.Test262.AtomicWaitGate.Arg
#print axioms JsProof.Test262.AtomicWaitGate.Arg.bound
#print axioms JsProof.Test262.AtomicWaitGate.Slot
#print axioms JsProof.Test262.AtomicWaitGate.Arg.fits
#print axioms JsProof.Test262.AtomicWaitGate.fraction
#print axioms JsProof.Test262.AtomicWaitGate.rounded
#print axioms JsProof.Test262.AtomicWaitGate.Event
#print axioms JsProof.Test262.AtomicWaitGate.Arg.events
#print axioms JsProof.Test262.AtomicWaitGate.Arg.coerce
#print axioms JsProof.Test262.AtomicWaitGate.throws_iff
#print axioms JsProof.Test262.AtomicWaitGate.Tail
#print axioms JsProof.Test262.AtomicWaitGate.Tail.op
#print axioms JsProof.Test262.AtomicWaitGate.Layout.valueSlot
#print axioms JsProof.Test262.AtomicWaitGate.Tail.valid
#print axioms JsProof.Test262.AtomicWaitGate.Call
#print axioms JsProof.Test262.AtomicWaitGate.Call.valid
#print axioms JsProof.Test262.AtomicWaitGate.Pending
#print axioms JsProof.Test262.AtomicWaitGate.Answer
#print axioms JsProof.Test262.AtomicWaitGate.Answer.value
#print axioms JsProof.Test262.AtomicWaitGate.Next
#print axioms JsProof.Test262.AtomicWaitGate.Route
#print axioms JsProof.Test262.AtomicWaitGate.Route.prepend
#print axioms JsProof.Test262.AtomicWaitGate.taking
#print axioms JsProof.Test262.AtomicWaitGate.Tail.route
#print axioms JsProof.Test262.AtomicWaitGate.Call.route
#print axioms JsProof.Test262.AtomicWaitGate.Record
#print axioms JsProof.Test262.AtomicWaitGate.Resume
#print axioms JsProof.Test262.AtomicWaitGate.Route.replay
#print axioms JsProof.Test262.AtomicWaitGate.Arg.convert
#print axioms JsProof.Test262.AtomicWaitGate.attempt
#print axioms JsProof.Test262.AtomicWaitGate.Tail.eval
#print axioms JsProof.Test262.AtomicWaitGate.Call.eval
#print axioms JsProof.Test262.AtomicWaitGate.folded
#print axioms JsProof.Test262.AtomicWaitGate.prepended
#print axioms JsProof.Test262.AtomicWaitGate.taken
#print axioms JsProof.Test262.AtomicWaitGate.Tail.sound
#print axioms JsProof.Test262.AtomicWaitGate.Call.sound
#print axioms JsProof.Test262.AtomicWaitGate.Stops
#print axioms JsProof.Test262.AtomicWaitGate.remember
#print axioms JsProof.Test262.AtomicWaitGate.remembered
#print axioms JsProof.Test262.AtomicWaitGate.Answer.injective
#print axioms JsProof.Test262.AtomicWaitGate.route_iff
#print axioms JsProof.Test262.AtomicWaitGate.Stops.unique
#print axioms JsProof.Test262.AtomicWaitGate.Stops.history
#print axioms JsProof.Test262.AtomicWaitGate.Stops.memory
#print axioms JsProof.Test262.AtomicWaitGate.ready
#print axioms JsProof.Test262.AtomicWaitGate.private_wait
#print axioms JsProof.Test262.AtomicWaitGate.notify_index
#print axioms JsProof.Test262.AtomicWaitGate.notify_count
#print axioms JsProof.Test262.AtomicWaitGate.private_zero
#print axioms JsProof.Test262.AtomicWaitGate.Layout.name
#print axioms JsProof.Test262.AtomicWaitGate.Arg.label
#print axioms JsProof.Test262.AtomicWaitGate.Tail.label
#print axioms JsProof.Test262.AtomicWaitGate.Call.label
#print axioms JsProof.Test262.AtomicWaitGate.errorName
#print axioms JsProof.Test262.AtomicWaitGate.Answer.label
#print axioms JsProof.Test262.AtomicWaitGate.Probe
#print axioms JsProof.Test262.AtomicWaitGate.Context
#print axioms JsProof.Test262.AtomicWaitGate.Program
#print axioms JsProof.Test262.AtomicWaitGate.Probe.valid
#print axioms JsProof.Test262.AtomicWaitGate.Probe.accepts
#print axioms JsProof.Test262.AtomicWaitGate.Probe.history
#print axioms JsProof.Test262.AtomicWaitGate.Probe.Checked
#print axioms JsProof.Test262.AtomicWaitGate.accepted_iff
#print axioms JsProof.Test262.AtomicWaitGate.Answer.agrees
#print axioms JsProof.Test262.AtomicWaitGate.agrees_iff
#print axioms JsProof.Test262.AtomicWaitGate.execute
#print axioms JsProof.Test262.AtomicWaitGate.history
#print axioms JsProof.Test262.AtomicWaitGate.completed
#print axioms JsProof.Test262.AtomicWaitGate.Program.count
#print axioms JsProof.Test262.AtomicWaitGate.run
#print axioms JsProof.Test262.AtomicWaitGate.Runs
#print axioms JsProof.Test262.AtomicWaitGate.run_iff
#print axioms JsProof.Test262.AtomicWaitGate.Runs.history_exact
#print axioms JsProof.Test262.AtomicWaitGate.Runs.independent
#print axioms JsProof.Test262.AtomicWaitGate.Runs.untouched
#print axioms JsProof.Test262.AtomicWaitGate.part
#print axioms JsProof.Test262.AtomicWaitGate.lex
#print axioms JsProof.Test262.AtomicWaitGate.scanned
#print axioms JsProof.Test262.AtomicWaitGate.announce
#print axioms JsProof.Test262.AtomicWaitGate.readCount
#print axioms JsProof.Test262.AtomicWaitGate.sharedName
#print axioms JsProof.Test262.AtomicWaitGate.readLayout
#print axioms JsProof.Test262.AtomicWaitGate.readThrower
#print axioms JsProof.Test262.AtomicWaitGate.declarations
#print axioms JsProof.Test262.AtomicWaitGate.operand
#print axioms JsProof.Test262.AtomicWaitGate.callTail
#print axioms JsProof.Test262.AtomicWaitGate.readCall
#print axioms JsProof.Test262.AtomicWaitGate.fault
#print axioms JsProof.Test262.AtomicWaitGate.callback
#print axioms JsProof.Test262.AtomicWaitGate.message
#print axioms JsProof.Test262.AtomicWaitGate.probe
#print axioms JsProof.Test262.AtomicWaitGate.probes
#print axioms JsProof.Test262.AtomicWaitGate.readProgram
#print axioms JsProof.Test262.AtomicWaitGate.parse
#print axioms JsProof.Test262.AtomicWaitGate.consumed
#print axioms JsProof.Test262.AtomicWaitGate.succeeds
#print axioms JsProof.Test262.AtomicWaitGate.check
#print axioms JsProof.Test262.AtomicWaitGate.Effects
#print axioms JsProof.Test262.AtomicWaitGate.succeeds_iff
#print axioms JsProof.Test262.AtomicWaitGate.check_iff
#print axioms JsProof.Test262.AtomicWaitGate.Pass
#print axioms JsProof.Test262.AtomicWaitGate.pass_both
#print axioms JsProof.Test262.AtomicWaitGate.pass_sloppy
#print axioms JsProof.Test262.AtomicWaitGate.pass_strict
#print axioms JsProof.Test262.AtomicWaitGate.replay
#print axioms JsProof.Test262.AtomicWaitGate.Pass.observes
