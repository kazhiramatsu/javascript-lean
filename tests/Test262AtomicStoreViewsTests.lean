import Test262AtomicStoreViews
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicStoreViews.Tests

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

def functionBody (result := "0") :=
  "function ToInteger(v){v=+v;if(isNaN(v)){return " ++ result ++
  ";}if(v==0||!isFinite(v)){return v;}if(v<0){return -Math.floor(Math.abs(v));}" ++
  "return Math.floor(v);}"

def loop (xs : String) (big := false) (inc := "++") (rhs := "val") :=
  "const values=[" ++ xs ++ "];for(let i=0;i<values.length;i" ++ inc ++
  "){let val=values[i];assert.sameValue(Atomics.store(view,3,val)," ++
  (if big then "BigInt" else "ToInteger") ++
  "(" ++ rhs ++ "),'returned');control[0]=val;assert.sameValue(view[3],control[0],'read');}"

def plain (xs : String) := exampleScript (loop xs) ++ functionBody
def large (xs : String) := exampleScript (loop xs true) true

example : test (plain "-513,Math.PI,'17',undefined,{valueOf:function(){return 18;}}") = true :=
  by kernel_rfl
example : test (large "-3n,BigInt('9'),{valueOf:function(){return 12n;}}") true = true :=
  by kernel_rfl
example : test (plain "-0") = false := by kernel_rfl
example : test (plain "undefined,10n") = false := by kernel_rfl
example : test (large "1n,5") = false := by kernel_rfl
example : test (large "BigInt('bad')") = false := by kernel_rfl
example : test (large "") = false := by kernel_rfl
example : test (large "2n,,4n") = false := by kernel_rfl
example : test (large "{valueOf:function(){return\n2n;}}") = false := by kernel_rfl
example : test (large "{valueOf:function(){return/*\n*/2n;}}") = false := by kernel_rfl
example : test (large "{valueOf:function(){calls++;return 12n;}}") = false := by kernel_rfl
example : test (exampleScript (loop "1n" true "\n++") true) = false := by kernel_rfl
example : test (exampleScript (loop "1n" true "++" "val2") true) = false := by kernel_rfl
example : test (exampleScript (loop "1")) = false := by kernel_rfl
example : test (exampleScript (loop "1") ++ functionBody "1") = false := by kernel_rfl
example : test (exampleScript (loop "1") ++ functionBody "\n0") = false := by kernel_rfl
example : test (large "1n" ++ functionBody) = false := by kernel_rfl
example : test (large "1n" ++ "bad();") = false := by kernel_rfl
example : helper .negZero = some .negZero := by kernel_rfl
example : store false (.number .negZero) = some (.number 0) := by kernel_rfl
example : helper (.ofBits 0x400921fb54442d18) = some (.ofNat 3) := by kernel_rfl
example : store false .undef = some (.number 0) := by kernel_rfl
example : control false (.text [51,51]) = some (.number 33) := by kernel_rfl
example : calls [⟨true,.number .nan⟩,⟨false,.undef⟩,⟨true,.big 3⟩] = 6 := by kernel_rfl


end JsProof.Test262.AtomicStoreViews.Tests

#print axioms JsProof.Test262.AtomicStoreViews.Expr
#print axioms JsProof.Test262.AtomicStoreViews.Item
#print axioms JsProof.Test262.AtomicStoreViews.datum
#print axioms JsProof.Test262.AtomicStoreViews.primitive
#print axioms JsProof.Test262.AtomicStoreViews.Expr.eval
#print axioms JsProof.Test262.AtomicStoreViews.parsed_bigint
#print axioms JsProof.Test262.AtomicStoreViews.pi_intrinsic
#print axioms JsProof.Test262.AtomicStoreViews.objectOps
#print axioms JsProof.Test262.AtomicStoreViews.materialize
#print axioms JsProof.Test262.AtomicStoreViews.called
#print axioms JsProof.Test262.AtomicStoreViews.valueOf
#print axioms JsProof.Test262.AtomicStoreViews.Item.convert
#print axioms JsProof.Test262.AtomicStoreViews.Item.events
#print axioms JsProof.Test262.AtomicStoreViews.Item.converts
#print axioms JsProof.Test262.AtomicStoreViews.object_calls
#print axioms JsProof.Test262.AtomicStoreViews.toNumber
#print axioms JsProof.Test262.AtomicStoreViews.toBigInt
#print axioms JsProof.Test262.AtomicStoreViews.store
#print axioms JsProof.Test262.AtomicStoreViews.helper
#print axioms JsProof.Test262.AtomicStoreViews.Branch
#print axioms JsProof.Test262.AtomicStoreViews.branches
#print axioms JsProof.Test262.AtomicStoreViews.reference
#print axioms JsProof.Test262.AtomicStoreViews.control
#print axioms JsProof.Test262.AtomicStoreViews.Item.reduce
#print axioms JsProof.Test262.AtomicStoreViews.Worked
#print axioms JsProof.Test262.AtomicStoreViews.worked_iff
#print axioms JsProof.Test262.AtomicStoreViews.Worked.number
#print axioms JsProof.Test262.AtomicStoreViews.Worked.big
#print axioms JsProof.Test262.AtomicStoreViews.laneValue
#print axioms JsProof.Test262.AtomicStoreViews.control_input
#print axioms JsProof.Test262.AtomicStoreViews.Worked.encoded
#print axioms JsProof.Test262.AtomicStoreViews.prepare
#print axioms JsProof.Test262.AtomicStoreViews.Prepared
#print axioms JsProof.Test262.AtomicStoreViews.prepare_iff
#print axioms JsProof.Test262.AtomicStoreViews.Prepared.count
#print axioms JsProof.Test262.AtomicStoreViews.Body
#print axioms JsProof.Test262.AtomicStoreViews.Body.one
#print axioms JsProof.Test262.AtomicStoreViews.compile
#print axioms JsProof.Test262.AtomicStoreViews.Assigned
#print axioms JsProof.Test262.AtomicStoreViews.compile_iff
#print axioms JsProof.Test262.AtomicStoreViews.Assigned.count
#print axioms JsProof.Test262.AtomicStoreViews.Program
#print axioms JsProof.Test262.AtomicStoreViews.Program.target
#print axioms JsProof.Test262.AtomicStoreViews.Program.probes
#print axioms JsProof.Test262.AtomicStoreViews.count
#print axioms JsProof.Test262.AtomicStoreViews.Item.trace
#print axioms JsProof.Test262.AtomicStoreViews.trace
#print axioms JsProof.Test262.AtomicStoreViews.calls
#print axioms JsProof.Test262.AtomicStoreViews.Iteration
#print axioms JsProof.Test262.AtomicStoreViews.Worked.step
#print axioms JsProof.Test262.AtomicStoreViews.Loop
#print axioms JsProof.Test262.AtomicStoreViews.Assigned.loop
#print axioms JsProof.Test262.AtomicStoreViews.invoke
#print axioms JsProof.Test262.AtomicStoreViews.append_one
#print axioms JsProof.Test262.AtomicStoreViews.trace_count
#print axioms JsProof.Test262.AtomicStoreViews.Replay
#print axioms JsProof.Test262.AtomicStoreViews.replay_visits
#print axioms JsProof.Test262.AtomicStoreViews.run
#print axioms JsProof.Test262.AtomicStoreViews.Runs
#print axioms JsProof.Test262.AtomicStoreViews.run_iff
#print axioms JsProof.Test262.AtomicStoreViews.Runs.count
#print axioms JsProof.Test262.AtomicStoreViews.Realized
#print axioms JsProof.Test262.AtomicStoreViews.Runs.realized
#print axioms JsProof.Test262.AtomicStoreViews.part
#print axioms JsProof.Test262.AtomicStoreViews.lex
#print axioms JsProof.Test262.AtomicStoreViews.scanned
#print axioms JsProof.Test262.AtomicStoreViews.adjacent
#print axioms JsProof.Test262.AtomicStoreViews.returning
#print axioms JsProof.Test262.AtomicStoreViews.item
#print axioms JsProof.Test262.AtomicStoreViews.array
#print axioms JsProof.Test262.AtomicStoreViews.loopStart
#print axioms JsProof.Test262.AtomicStoreViews.body
#print axioms JsProof.Test262.AtomicStoreViews.toInteger
#print axioms JsProof.Test262.AtomicStoreViews.readProgram
#print axioms JsProof.Test262.AtomicStoreViews.parse
#print axioms JsProof.Test262.AtomicStoreViews.consumed
#print axioms JsProof.Test262.AtomicStoreViews.succeeds
#print axioms JsProof.Test262.AtomicStoreViews.check
#print axioms JsProof.Test262.AtomicStoreViews.Effects
#print axioms JsProof.Test262.AtomicStoreViews.succeeds_iff
#print axioms JsProof.Test262.AtomicStoreViews.check_iff
#print axioms JsProof.Test262.AtomicStoreViews.Pass
#print axioms JsProof.Test262.AtomicStoreViews.pass_both
#print axioms JsProof.Test262.AtomicStoreViews.pass_sloppy
#print axioms JsProof.Test262.AtomicStoreViews.pass_strict
#print axioms JsProof.Test262.AtomicStoreViews.replay
#print axioms JsProof.Test262.AtomicStoreViews.Pass.observes
