import Test262AtomicCaptured
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicCaptured.Tests

def test (s : String) (detach := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkAs detach p






def beginScript (name : String) (size : String) (shared := false) :=
  let cls := if shared then "SharedArrayBuffer" else "ArrayBuffer"
  "var " ++ name ++ "=new " ++ cls ++ "(" ++ size ++ ");var ta=new Int32Array(" ++ name ++ ");"

def mutate (statement : String) (gap := " ") :=
  "var index={valueOf(){" ++ statement ++ ";return" ++ gap ++ "0;}};"

def ending (name expected : String) :=
  "assert.sameValue(" ++ name ++ ".byteLength," ++ expected ++ ");"

def later (name : String) :=
  "var " ++ name ++ "={valueOf(){throw new Test262Error('Unexpected " ++ name ++ " coercion');}};"

def raising (method args : String) :=
  "assert.throws(RangeError,function(){Atomics." ++ method ++ "(ta,index," ++ args ++ ");});"

def privateCall := "assert.sameValue(Atomics.notify(ta,index),0);"

def grow (method : String) (tail := "value,timeout") :=
  beginScript "gsab" "0,{maxByteLength:4}" true ++ mutate "gsab.grow(4)" ++ later "value" ++
  later "timeout" ++ raising method tail

def resize (start size : String) (post := "4") :=
  beginScript "rab" (start ++ ",{maxByteLength:4}") ++ mutate ("rab.resize(" ++ size ++ ")") ++
  later "count" ++ raising "notify" "count" ++ ending "rab" post

def detach := beginScript "ab" "4" ++ mutate "$DETACHBUFFER(ab)" ++ privateCall ++ ending "ab" "0"

example : test (grow "wait" ++ ending "gsab" "4") = true := by kernel_rfl
example : test (grow "waitAsync" ++ ending "gsab" "4") = true := by kernel_rfl
example : test (grow "wait" ++ ending "gsab" "0") = false := by kernel_rfl
example : test (grow "wait" "timeout,value" ++ ending "gsab" "4") = false := by kernel_rfl
example : test (grow "wait" ++ ending "rab" "4") = false := by kernel_rfl
example : test (grow "notify" ++ ending "gsab" "4") = false := by kernel_rfl
example : test (grow "wait" ++ ending "gsab" "4" ++ "tail();") = false := by kernel_rfl
example : test (beginScript "gsab" "0,{maxByteLength:4}" true ++ mutate "gsab.grow(4)" ++
    later "count" ++ raising "notify" "count" ++ ending "gsab" "4") = true := by kernel_rfl
example : test (resize "0" "4") = true := by kernel_rfl
example : test (resize "4" "0" "0") = false := by kernel_rfl
example : test (resize "0" "0" "0") = false := by kernel_rfl
example : test (beginScript "rab" "4,{maxByteLength:4}" ++ mutate "rab.resize(0)" ++
    privateCall ++ ending "rab" "0") = true := by kernel_rfl
example : test (beginScript "rab" "4,{maxByteLength:4}" ++ mutate "rab.resize(0)" "\n" ++
    privateCall ++ ending "rab" "0") = false := by kernel_rfl
example : test detach true = true := by kernel_rfl
example : test detach = false := by kernel_rfl
example : test (resize "0" "4") true = false := by kernel_rfl
example : Change.detach.after.length = none := by kernel_rfl
example : Change.shrink.after.length = some 0 := by kernel_rfl
example : Change.grow.before.length = some 0 := by kernel_rfl
example : Change.grow.after.length = some 1 := by kernel_rfl
example : (counter 91 true).read (publish 91 true Objects.DataViews.zeros) = 4 :=
  by kernel_rfl
example : (counter 91 false).read (publish 91 false Objects.DataViews.zeros) = 4 :=
  by kernel_rfl


end JsProof.Test262.AtomicCaptured.Tests

#print axioms JsProof.Test262.AtomicCaptured.counter
#print axioms JsProof.Test262.AtomicCaptured.sampleLength
#print axioms JsProof.Test262.AtomicCaptured.changeLength
#print axioms JsProof.Test262.AtomicCaptured.schedule
#print axioms JsProof.Test262.AtomicCaptured.growth
#print axioms JsProof.Test262.AtomicCaptured.compared
#print axioms JsProof.Test262.AtomicCaptured.publish
#print axioms JsProof.Test262.AtomicCaptured.Published
#print axioms JsProof.Test262.AtomicCaptured.published
#print axioms JsProof.Test262.AtomicCaptured.Published.frame
#print axioms JsProof.Test262.AtomicCaptured.Published.fresh_zero
#print axioms JsProof.Test262.AtomicCaptured.allocation
#print axioms JsProof.Test262.AtomicCaptured.Change
#print axioms JsProof.Test262.AtomicCaptured.Change.name
#print axioms JsProof.Test262.AtomicCaptured.Change.growing
#print axioms JsProof.Test262.AtomicCaptured.Change.shared
#print axioms JsProof.Test262.AtomicCaptured.Change.layout
#print axioms JsProof.Test262.AtomicCaptured.Change.initial
#print axioms JsProof.Test262.AtomicCaptured.Change.last
#print axioms JsProof.Test262.AtomicCaptured.byteLength
#print axioms JsProof.Test262.AtomicCaptured.Change.before
#print axioms JsProof.Test262.AtomicCaptured.Change.after
#print axioms JsProof.Test262.AtomicCaptured.Change.count
#print axioms JsProof.Test262.AtomicCaptured.Change.witness
#print axioms JsProof.Test262.AtomicCaptured.Resized
#print axioms JsProof.Test262.AtomicCaptured.resized
#print axioms JsProof.Test262.AtomicCaptured.Change.Realized
#print axioms JsProof.Test262.AtomicCaptured.Change.realized
#print axioms JsProof.Test262.AtomicCaptured.State
#print axioms JsProof.Test262.AtomicCaptured.Change.begin
#print axioms JsProof.Test262.AtomicCaptured.Change.endState
#print axioms JsProof.Test262.AtomicCaptured.Change.convert
#print axioms JsProof.Test262.AtomicCaptured.Change.effect
#print axioms JsProof.Test262.AtomicCaptured.Form
#print axioms JsProof.Test262.AtomicCaptured.Form.op
#print axioms JsProof.Test262.AtomicCaptured.Form.raises
#print axioms JsProof.Test262.AtomicCaptured.Form.result
#print axioms JsProof.Test262.AtomicCaptured.Form.target
#print axioms JsProof.Test262.AtomicCaptured.isShared
#print axioms JsProof.Test262.AtomicCaptured.Resume
#print axioms JsProof.Test262.AtomicCaptured.Form.rest
#print axioms JsProof.Test262.AtomicCaptured.Form.perform
#print axioms JsProof.Test262.AtomicCaptured.Form.compatible
#print axioms JsProof.Test262.AtomicCaptured.compatible_iff
#print axioms JsProof.Test262.AtomicCaptured.saved
#print axioms JsProof.Test262.AtomicCaptured.stale
#print axioms JsProof.Test262.AtomicCaptured.grew
#print axioms JsProof.Test262.AtomicCaptured.shrank
#print axioms JsProof.Test262.AtomicCaptured.observed
#print axioms JsProof.Test262.AtomicCaptured.Change.detached
#print axioms JsProof.Test262.AtomicCaptured.Program
#print axioms JsProof.Test262.AtomicCaptured.run
#print axioms JsProof.Test262.AtomicCaptured.Runs
#print axioms JsProof.Test262.AtomicCaptured.run_iff
#print axioms JsProof.Test262.AtomicCaptured.Runs.assertions
#print axioms JsProof.Test262.AtomicCaptured.Runs.capture
#print axioms JsProof.Test262.AtomicCaptured.lex
#print axioms JsProof.Test262.AtomicCaptured.storage
#print axioms JsProof.Test262.AtomicCaptured.valueOf
#print axioms JsProof.Test262.AtomicCaptured.conversion
#print axioms JsProof.Test262.AtomicCaptured.poison
#print axioms JsProof.Test262.AtomicCaptured.declaration
#print axioms JsProof.Test262.AtomicCaptured.assertion
#print axioms JsProof.Test262.AtomicCaptured.readProgram
#print axioms JsProof.Test262.AtomicCaptured.parse
#print axioms JsProof.Test262.AtomicCaptured.consumed
#print axioms JsProof.Test262.AtomicCaptured.succeeds
#print axioms JsProof.Test262.AtomicCaptured.check
#print axioms JsProof.Test262.AtomicCaptured.Effects
#print axioms JsProof.Test262.AtomicCaptured.succeeds_iff
#print axioms JsProof.Test262.AtomicCaptured.check_iff
#print axioms JsProof.Test262.AtomicCaptured.Pass
#print axioms JsProof.Test262.AtomicCaptured.pass_both
#print axioms JsProof.Test262.AtomicCaptured.pass_sloppy
#print axioms JsProof.Test262.AtomicCaptured.pass_strict
#print axioms JsProof.Test262.AtomicCaptured.replay
#print axioms JsProof.Test262.AtomicCaptured.checkAs
#print axioms JsProof.Test262.AtomicCaptured.PassAs
#print axioms JsProof.Test262.AtomicCaptured.pass_as
#print axioms JsProof.Test262.AtomicCaptured.PassAs.observes
