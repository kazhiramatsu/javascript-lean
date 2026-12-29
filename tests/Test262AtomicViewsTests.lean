import Test262AtomicViews
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicViews.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def exampleScript (p : String) (big := false) (idx := "Idx") (use := "Idx") :=
  let suffix := if big then "n" else ""
  let names := if big then "testWithBigIntTypedArrayConstructors" else
    "var views=nonClampedIntArrayConstructors.slice();testWithTypedArrayConstructors"
  "var sab=new SharedArrayBuffer(1024);var ab=new ArrayBuffer(16);" ++ names ++
  "(function(TA){var view=new TA(sab,32,20);var control=new TA(ab,0,2);" ++ p ++
  "testWithAtomicsInBoundsIndices(function(IdxGen){let Idx=IdxGen(view);view.fill(0" ++ suffix ++ ");" ++
  "Atomics.store(view," ++ idx ++ ",37" ++ suffix ++ ");" ++
  "assert.sameValue(Atomics.load(view," ++ use ++ "),37" ++ suffix ++ ",'stored');});}," ++
  (if big then "null" else "views") ++ ",['passthrough']);"

def add :=
  "view[8]=9;assert.sameValue(Atomics.add(view,8,-5),9,'observed');" ++
  "assert.sameValue(view[8],4,'post');"

def previous :=
  "control[0]=-5n;view[3]=-5n;assert.sameValue(Atomics.compareExchange(view,3,-5n,12n)," ++
  "control[0],'old');assert.sameValue(view[3],12n,'commit');"

def bits :=
  "view[8]=0x33333333;control[0]=0x33333333;" ++
  "assert.sameValue(Atomics.and(view,8,0x55555555),control[0],'before');" ++
  "control[0]=0x11111111;assert.sameValue(view[8],control[0],'after');"

def checkSlot (index value : String) :=
  "view[0]=8;assert.sameValue(Atomics.exchange(view," ++ index ++ ",4)," ++ value ++ ",'old');"

example : test (exampleScript add) = true := by kernel_rfl
example : test (exampleScript previous true) true = true := by kernel_rfl
example : test (exampleScript bits) = true := by kernel_rfl
example : test (exampleScript
    "view[3]=0x77n;assert.sameValue(Atomics.xor(view,3,0x11n),119n,'old');" true) =
    true := by kernel_rfl
example : test (exampleScript (checkSlot "0" "8")) = true := by kernel_rfl
example : test (exampleScript (checkSlot "0" "4")) = false := by kernel_rfl
example : test (exampleScript (checkSlot "1" "8")) = false := by kernel_rfl
example : test (exampleScript (checkSlot "20" "8")) = false := by kernel_rfl
example : test (exampleScript (checkSlot "0" "8n")) = false := by kernel_rfl
example : test (exampleScript add true) = false := by kernel_rfl
example : test (exampleScript add false "0") = false := by kernel_rfl
example : test (exampleScript add false "Idx" "view") = false := by kernel_rfl
example : test (exampleScript "" true) = false := by kernel_rfl
example : test (exampleScript add ++ "unseen();") = false := by kernel_rfl
example : test (exampleScript "assert.sameValue(view[3],0,'unknown');") = false := by kernel_rfl
example : test (exampleScript "view[3]=0;assert.sameValue(view[3],control[0],'unknown');") =
    false := by kernel_rfl
example : test (exampleScript "view[19]=0;assert.sameValue(view[19],-0,'signed');") =
    false := by kernel_rfl
example : (lex "0xn").isOk = false := by kernel_rfl
example : (lex "0xABnname").isOk = false := by kernel_rfl
example : (lex "02n").isOk = false := by kernel_rfl
example : (lex "12n_").isOk = false := by kernel_rfl
example : generators.map Generator.index = [0,0,0,0,0,0,0,0,19,0,0] := by kernel_rfl


end JsProof.Test262.AtomicViews.Tests

#print axioms JsProof.Test262.AtomicViews.kinds
#print axioms JsProof.Test262.AtomicViews.layout
#print axioms JsProof.Test262.AtomicViews.span
#print axioms JsProof.Test262.AtomicViews.comparison
#print axioms JsProof.Test262.AtomicViews.layout_size
#print axioms JsProof.Test262.AtomicViews.widths
#print axioms JsProof.Test262.AtomicViews.within
#print axioms JsProof.Test262.AtomicViews.apart
#print axioms JsProof.Test262.AtomicViews.indexOf
#print axioms JsProof.Test262.AtomicViews.accessible
#print axioms JsProof.Test262.AtomicViews.literal_index
#print axioms JsProof.Test262.AtomicViews.Shape
#print axioms JsProof.Test262.AtomicViews.properties
#print axioms JsProof.Test262.AtomicViews.realm
#print axioms JsProof.Test262.AtomicViews.ops
#print axioms JsProof.Test262.AtomicViews.converted
#print axioms JsProof.Test262.AtomicViews.call
#print axioms JsProof.Test262.AtomicViews.password
#print axioms JsProof.Test262.AtomicViews.first
#print axioms JsProof.Test262.AtomicViews.second
#print axioms JsProof.Test262.AtomicViews.Generator
#print axioms JsProof.Test262.AtomicViews.generators
#print axioms JsProof.Test262.AtomicViews.Generator.raw
#print axioms JsProof.Test262.AtomicViews.Generator.index
#print axioms JsProof.Test262.AtomicViews.Generator.bound
#print axioms JsProof.Test262.AtomicViews.Generator.indexed
#print axioms JsProof.Test262.AtomicViews.Generator.reused
#print axioms JsProof.Test262.AtomicViews.Expect
#print axioms JsProof.Test262.AtomicViews.Instruction
#print axioms JsProof.Test262.AtomicViews.Instruction.assertion
#print axioms JsProof.Test262.AtomicViews.Cache
#print axioms JsProof.Test262.AtomicViews.Cache.observe
#print axioms JsProof.Test262.AtomicViews.Cache.input
#print axioms JsProof.Test262.AtomicViews.Expect.check
#print axioms JsProof.Test262.AtomicViews.update
#print axioms JsProof.Test262.AtomicViews.Updated
#print axioms JsProof.Test262.AtomicViews.update_iff
#print axioms JsProof.Test262.AtomicViews.execute
#print axioms JsProof.Test262.AtomicViews.Executed
#print axioms JsProof.Test262.AtomicViews.execute_iff
#print axioms JsProof.Test262.AtomicViews.Realizes
#print axioms JsProof.Test262.AtomicViews.fresh
#print axioms JsProof.Test262.AtomicViews.Realizes.read
#print axioms JsProof.Test262.AtomicViews.blind
#print axioms JsProof.Test262.AtomicViews.Realizes.transfer
#print axioms JsProof.Test262.AtomicViews.memory
#print axioms JsProof.Test262.AtomicViews.Expect.Observed
#print axioms JsProof.Test262.AtomicViews.Realizes.observed
#print axioms JsProof.Test262.AtomicViews.Accessed
#print axioms JsProof.Test262.AtomicViews.Updated.realize
#print axioms JsProof.Test262.AtomicViews.History
#print axioms JsProof.Test262.AtomicViews.Executed.realize
#print axioms JsProof.Test262.AtomicViews.Accessed.record
#print axioms JsProof.Test262.AtomicViews.Accessed.control
#print axioms JsProof.Test262.AtomicViews.Accessed.framed
#print axioms JsProof.Test262.AtomicViews.History.framed
#print axioms JsProof.Test262.AtomicViews.Accessed.unique
#print axioms JsProof.Test262.AtomicViews.History.unique
#print axioms JsProof.Test262.AtomicViews.History.append
#print axioms JsProof.Test262.AtomicViews.fill
#print axioms JsProof.Test262.AtomicViews.filled
#print axioms JsProof.Test262.AtomicViews.Boundary
#print axioms JsProof.Test262.AtomicViews.Boundary.probe
#print axioms JsProof.Test262.AtomicViews.Verified
#print axioms JsProof.Test262.AtomicViews.verified
#print axioms JsProof.Test262.AtomicViews.Boundary.iteration
#print axioms JsProof.Test262.AtomicViews.Boundary.body
#print axioms JsProof.Test262.AtomicViews.full_range
#print axioms JsProof.Test262.AtomicViews.Verified.iteration
#print axioms JsProof.Test262.AtomicViews.Verified.loop
#print axioms JsProof.Test262.AtomicViews.Program
#print axioms JsProof.Test262.AtomicViews.Program.code
#print axioms JsProof.Test262.AtomicViews.Program.probes
#print axioms JsProof.Test262.AtomicViews.Program.checkLane
#print axioms JsProof.Test262.AtomicViews.Ready
#print axioms JsProof.Test262.AtomicViews.found_iff
#print axioms JsProof.Test262.AtomicViews.ready_iff
#print axioms JsProof.Test262.AtomicViews.Ready.whole
#print axioms JsProof.Test262.AtomicViews.Ready.indices
#print axioms JsProof.Test262.AtomicViews.Ready.gate
#print axioms JsProof.Test262.AtomicViews.Visits
#print axioms JsProof.Test262.AtomicViews.Visits.unique
#print axioms JsProof.Test262.AtomicViews.Visits.preserves
#print axioms JsProof.Test262.AtomicViews.run
#print axioms JsProof.Test262.AtomicViews.Runs
#print axioms JsProof.Test262.AtomicViews.run_iff
#print axioms JsProof.Test262.AtomicViews.Runs.sequence
#print axioms JsProof.Test262.AtomicViews.digitValue
#print axioms JsProof.Test262.AtomicViews.numeral
#print axioms JsProof.Test262.AtomicViews.numeric
#print axioms JsProof.Test262.AtomicViews.part
#print axioms JsProof.Test262.AtomicViews.lex
#print axioms JsProof.Test262.AtomicViews.scanned
#print axioms JsProof.Test262.AtomicViews.asNat
#print axioms JsProof.Test262.AtomicViews.scalar
#print axioms JsProof.Test262.AtomicViews.operands
#print axioms JsProof.Test262.AtomicViews.method
#print axioms JsProof.Test262.AtomicViews.callStep
#print axioms JsProof.Test262.AtomicViews.fixture
#print axioms JsProof.Test262.AtomicViews.finish
#print axioms JsProof.Test262.AtomicViews.indexed
#print axioms JsProof.Test262.AtomicViews.sample
#print axioms JsProof.Test262.AtomicViews.same
#print axioms JsProof.Test262.AtomicViews.assignment
#print axioms JsProof.Test262.AtomicViews.measured
#print axioms JsProof.Test262.AtomicViews.message
#print axioms JsProof.Test262.AtomicViews.expectation
#print axioms JsProof.Test262.AtomicViews.assertion
#print axioms JsProof.Test262.AtomicViews.front
#print axioms JsProof.Test262.AtomicViews.indexedStep
#print axioms JsProof.Test262.AtomicViews.endLoop
#print axioms JsProof.Test262.AtomicViews.readProgram
#print axioms JsProof.Test262.AtomicViews.parse
#print axioms JsProof.Test262.AtomicViews.consumed
#print axioms JsProof.Test262.AtomicViews.succeeds
#print axioms JsProof.Test262.AtomicViews.check
#print axioms JsProof.Test262.AtomicViews.Effects
#print axioms JsProof.Test262.AtomicViews.succeeds_iff
#print axioms JsProof.Test262.AtomicViews.check_iff
#print axioms JsProof.Test262.AtomicViews.Pass
#print axioms JsProof.Test262.AtomicViews.pass_both
#print axioms JsProof.Test262.AtomicViews.pass_sloppy
#print axioms JsProof.Test262.AtomicViews.pass_strict
#print axioms JsProof.Test262.AtomicViews.replay
#print axioms JsProof.Test262.AtomicViews.Pass.observes
