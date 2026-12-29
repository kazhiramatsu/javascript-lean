import Test262AtomicAccess
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicAccess.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def valid (h : Includes) (s : String) (n : Nat) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkAs h p && p.probes == n

def thrown (call : String) (range := false) (label := false) : String :=
  "assert.throws(" ++ (if range then "RangeError" else "TypeError") ++
    ",function(){Atomics." ++ call ++ ";}" ++ (if label then ",'diagnostic'" else "") ++ ");"

def other (call : String) (range := false) :=
  "testWithAtomicsNonViewValues(function(nonView){" ++ thrown call range ++ "});"

example : valid .atomics (other "exchange(nonView,2,2)") 24 = true := by kernel_rfl
example : valid .both (other "exchange(nonView,2,2)") 24 = false := by kernel_rfl
example : valid .atomics (other "exchange(nonView,2,2)") 23 = false := by kernel_rfl
example : test (other "load(nonView,0)" ++ "foo();") = false := by kernel_rfl
example : test (other "load(view,0)") = false := by kernel_rfl
example : test (other "load(nonView,0,0)") = false := by kernel_rfl
example : test (other "load(nonView,0)" true) = false := by kernel_rfl
example : test (other "load(nonView,IdxGen(nonView))") = false := by kernel_rfl

def poison (name : String) (line := " ") :=
  "var " ++ name ++ "={valueOf(){throw" ++ line ++ "new Test262Error('unexpected');}};"

def poisonedCall (call name : String) (line := " ") :=
  poison name line ++ "for(var badArrayType of nonAtomicsFriendlyTypedArrayConstructors){" ++
    "var typedArray=new badArrayType(new SharedArrayBuffer(8));" ++ thrown call ++ "}"

example : valid .typed (poisonedCall "compareExchange(typedArray,1,10,replacementValue)"
    "replacementValue") 4 = true := by kernel_rfl
example : test (poisonedCall "compareExchange(typedArray,1,replacementValue,10)"
    "replacementValue") = false := by kernel_rfl
example : test (poisonedCall "compareExchange(typedArray,1,10,expectedValue)"
    "replacementValue") = false := by kernel_rfl
example : test (poisonedCall "compareExchange(typedArray,1,10,2)"
    "replacementValue") = false := by kernel_rfl
example : test (poisonedCall "store(typedArray,index,10)" "index" "/*\n*/") = false := by kernel_rfl

def singleLoad := poison "index" ++
  "testWithNonAtomicsFriendlyTypedArrayConstructors(function(TA){const typedArray=new TA(" ++
  "new SharedArrayBuffer(8));" ++ thrown "load(typedArray,index)" ++ "},['passthrough']);"

example : valid .typed singleLoad 4 = true := by kernel_rfl

def present := "assert.sameValue(typeof Atomics.waitAsync,'function','native');"
def filteredCall (call : String) (line := " ") :=
  poison "count" ++ "var badArrayTypes=typedArrayConstructors.filter(function(TA){return" ++ line ++
  "TA!==Int32Array;});for(const badArrayType of badArrayTypes){" ++
  "const typedArray=new badArrayType(new SharedArrayBuffer(8));" ++ thrown call ++ "}"

example : valid .typed (filteredCall "notify(typedArray,2,count)") 9 = true := by kernel_rfl
example : test (filteredCall "notify(typedArray,2,count)" "\n") = false := by kernel_rfl
example : test (filteredCall "store(typedArray,2,count)") = false := by kernel_rfl

def timeoutCheck := poison "timeout" ++
  "var nonSharedArrayTypes=[Int8Array,Uint8Array,Int16Array,Uint16Array,Uint32Array," ++
  "Uint8ClampedArray,Float32Array,Float64Array];for(var nonSharedArrayType of nonSharedArrayTypes){" ++
  "const typedArray=new nonSharedArrayType(new SharedArrayBuffer(8));" ++
  thrown "waitAsync(typedArray,2,0,timeout)" false true ++ "}"

example : valid .core (present ++ timeoutCheck) 9 = true := by kernel_rfl
example : valid .typed (present ++ timeoutCheck) 9 = false := by kernel_rfl
example : test timeoutCheck = false := by kernel_rfl

def boundaries (call receiver : String) (async := false) :=
  "testWithAtomicsOutOfBoundsIndices(function(IdxGen){" ++
  thrown (call ++ "(" ++ receiver ++ ",IdxGen(" ++ receiver ++ "),0n,0)") true async ++ "});"

def waitOn := "const i64a=new BigInt64Array(new SharedArrayBuffer(BigInt64Array.BYTES_PER_ELEMENT*4));"

example : valid .atomics (waitOn ++ boundaries "wait" "i64a") 7 = true := by kernel_rfl
example : valid .atomics (present ++ waitOn ++ boundaries "waitAsync" "i64a" true) 8 = true :=
  by kernel_rfl
example : test (waitOn ++ boundaries "wait" "i32a") = false := by kernel_rfl

def withRange (call : String) :=
  "testWithAtomicsOutOfBoundsIndices(function(IdxGen){" ++ thrown call true ++ "});"

def bigCall (call : String) (line := " ") :=
  "const sab=new SharedArrayBuffer(BigInt64Array.BYTES_PER_ELEMENT*2);" ++
  "testWithBigIntTypedArrayConstructors(TA" ++ line ++ "=>{let view=new TA(sab);" ++
  withRange call ++ "},null,['passthrough']);"

example : valid .both (bigCall "xor(view,IdxGen(view),0n)") 14 = true := by kernel_rfl
example : valid .both (bigCall "compareExchange(view,IdxGen(view),1,0n)") 14 = true :=
  by kernel_rfl
example : test (bigCall "or(view,IdxGen(view),10n)" "\n") = false := by kernel_rfl
example : test (bigCall "or(view,IdxGen(view),10nA)") = false := by kernel_rfl
example : test (bigCall "or(view,IdxGen(view),10 n)") = false := by kernel_rfl
example : test (bigCall "or(view,0,10n)") = false := by kernel_rfl
example : test (bigCall "or(view,IdxGen(sab),10n)") = false := by kernel_rfl

def intHead := "const sab=new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*2);"
def filteredView :=
  intHead ++ "const views=nonClampedIntArrayConstructors.slice();testWithTypedArrayConstructors(" ++
  "function(TA){var view=new TA(sab);" ++ withRange "load(view,IdxGen(view))" ++
  "},views,['passthrough']);"
def excludeView := intHead ++ "testWithAtomicsFriendlyTypedArrayConstructors(function(TA){" ++
  "const view=new TA(sab);" ++ withRange "store(view,IdxGen(view),2)" ++ "},null,['passthrough']);"

example : valid .both filteredView 42 = true := by kernel_rfl
example : valid .both excludeView 294 = true := by kernel_rfl
example : valid .both excludeView 42 = false := by kernel_rfl

def fixed (k : Objects.TypedArrays.Element) (shared := true) : Target :=
  ⟨some (Receiver.fixed k 8).record,shared⟩

def touched : Request Nat := fun s => (.error .test262Error,s+1)
def zero : Request Nat := fun s => (.ok 0,s)
def bump (_ : Location) (s : Nat) : Except Fault Nat × Nat := (.ok s,s+1)

example : invoke .wait (fixed .int32 false) touched bump 7 = (.error .typeError,7) := by kernel_rfl
example : invoke .notify (fixed .int32 false) touched bump 7 = (.error .test262Error,8) :=
  by kernel_rfl
example : invoke .waitAsync (fixed .bigUint64) touched bump 7 = (.error .typeError,7) :=
  by kernel_rfl
example : invoke .exchange (fixed .bigUint64) touched bump 7 = (.error .test262Error,8) :=
  by kernel_rfl
example : invoke .load (fixed .int16) zero bump 7 = (.ok 7,8) := by kernel_rfl
example : invoke .store (fixed .clamped) zero bump 7 = (.error .typeError,7) := by kernel_rfl
example : invoke .load ⟨some ⟨0,⟨.int16,1,2,some 4⟩,.live 8⟩,true⟩ touched bump 7 =
    (.error .typeError,7) := by kernel_rfl
example : invoke .load ⟨some ⟨0,⟨.int16,1,2,some 3⟩,.live 8⟩,false⟩
    (fun s => (.ok 2,s+1)) (fun loc s => (.ok loc.offset,s+2)) 7 = (.ok 6,10) := by kernel_rfl
example : invoke .load ⟨some ⟨0,⟨.uint8,1,0,none⟩,.detached⟩,false⟩ touched bump 7 =
    (.error .typeError,7) := by kernel_rfl
example : invoke .load (fixed .int32) (fun s => (.ok 2,s+1)) bump 7 =
    (.error .rangeError,8) := by kernel_rfl
example : invoke .load (fixed .int32) (fun s => (.ok 1,s+1)) bump 7 = (.ok 8,9) :=
  by kernel_rfl


end JsProof.Test262.AtomicAccess.Tests

#print axioms JsProof.Test262.AtomicAccess.Op
#print axioms JsProof.Test262.AtomicAccess.Op.name
#print axioms JsProof.Test262.AtomicAccess.Op.waits
#print axioms JsProof.Test262.AtomicAccess.Op.waitable
#print axioms JsProof.Test262.AtomicAccess.Op.accepts
#print axioms JsProof.Test262.AtomicAccess.Target
#print axioms JsProof.Test262.AtomicAccess.Checked
#print axioms JsProof.Test262.AtomicAccess.validate
#print axioms JsProof.Test262.AtomicAccess.checked_iff
#print axioms JsProof.Test262.AtomicAccess.Fault
#print axioms JsProof.Test262.AtomicAccess.Location
#print axioms JsProof.Test262.AtomicAccess.Checked.loc
#print axioms JsProof.Test262.AtomicAccess.Request
#print axioms JsProof.Test262.AtomicAccess.access
#print axioms JsProof.Test262.AtomicAccess.invoke
#print axioms JsProof.Test262.AtomicAccess.stopped
#print axioms JsProof.Test262.AtomicAccess.before_index
#print axioms JsProof.Test262.AtomicAccess.index_throw
#print axioms JsProof.Test262.AtomicAccess.too_large
#print axioms JsProof.Test262.AtomicAccess.reached_iff
#print axioms JsProof.Test262.AtomicAccess.fixed_span
#print axioms JsProof.Test262.AtomicAccess.Hook
#print axioms JsProof.Test262.AtomicAccess.Index
#print axioms JsProof.Test262.AtomicAccess.numberIndex
#print axioms JsProof.Test262.AtomicAccess.numberIndex_iff
#print axioms JsProof.Test262.AtomicAccess.Conversion
#print axioms JsProof.Test262.AtomicAccess.convert
#print axioms JsProof.Test262.AtomicAccess.string_conversion
#print axioms JsProof.Test262.AtomicAccess.Edge
#print axioms JsProof.Test262.AtomicAccess.edges
#print axioms JsProof.Test262.AtomicAccess.Edge.make
#print axioms JsProof.Test262.AtomicAccess.Edge.hooks
#print axioms JsProof.Test262.AtomicAccess.Conversion.request
#print axioms JsProof.Test262.AtomicAccess.Edge.outcome
#print axioms JsProof.Test262.AtomicAccess.Edge.expected
#print axioms JsProof.Test262.AtomicAccess.Edge.generated
#print axioms JsProof.Test262.AtomicAccess.Edge.fails
#print axioms JsProof.Test262.AtomicAccess.Family
#print axioms JsProof.Test262.AtomicAccess.Includes
#print axioms JsProof.Test262.AtomicAccess.Slot
#print axioms JsProof.Test262.AtomicAccess.Slot.name
#print axioms JsProof.Test262.AtomicAccess.Op.slots
#print axioms JsProof.Test262.AtomicAccess.Arg
#print axioms JsProof.Test262.AtomicAccess.Roster
#print axioms JsProof.Test262.AtomicAccess.Roster.family
#print axioms JsProof.Test262.AtomicAccess.Roster.includes
#print axioms JsProof.Test262.AtomicAccess.Program
#print axioms JsProof.Test262.AtomicAccess.NonView
#print axioms JsProof.Test262.AtomicAccess.nonViews
#print axioms JsProof.Test262.AtomicAccess.signedUnsigned
#print axioms JsProof.Test262.AtomicAccess.floats
#print axioms JsProof.Test262.AtomicAccess.typed
#print axioms JsProof.Test262.AtomicAccess.explicit
#print axioms JsProof.Test262.AtomicAccess.Roster.elements
#print axioms JsProof.Test262.AtomicAccess.Roster.bytes
#print axioms JsProof.Test262.AtomicAccess.Factory
#print axioms JsProof.Test262.AtomicAccess.Roster.factories
#print axioms JsProof.Test262.AtomicAccess.Receiver
#print axioms JsProof.Test262.AtomicAccess.Receiver.fixed
#print axioms JsProof.Test262.AtomicAccess.Receiver.target
#print axioms JsProof.Test262.AtomicAccess.Receiver.allocates
#print axioms JsProof.Test262.AtomicAccess.Receiver.accurate
#print axioms JsProof.Test262.AtomicAccess.Trial
#print axioms JsProof.Test262.AtomicAccess.Roster.trials
#print axioms JsProof.Test262.AtomicAccess.Program.probes
#print axioms JsProof.Test262.AtomicAccess.roster_sizes
#print axioms JsProof.Test262.AtomicAccess.correctSlot
#print axioms JsProof.Test262.AtomicAccess.placed
#print axioms JsProof.Test262.AtomicAccess.placed_arity
#print axioms JsProof.Test262.AtomicAccess.Arg.poison
#print axioms JsProof.Test262.AtomicAccess.Arg.literal
#print axioms JsProof.Test262.AtomicAccess.payload
#print axioms JsProof.Test262.AtomicAccess.Program.ready
#print axioms JsProof.Test262.AtomicAccess.Trial.allowed
#print axioms JsProof.Test262.AtomicAccess.CheckedTrial
#print axioms JsProof.Test262.AtomicAccess.allowed_iff
#print axioms JsProof.Test262.AtomicAccess.Trial.fault
#print axioms JsProof.Test262.AtomicAccess.Trial.hooks
#print axioms JsProof.Test262.AtomicAccess.Trial.request
#print axioms JsProof.Test262.AtomicAccess.CheckedTrial.stops
#print axioms JsProof.Test262.AtomicAccess.Report
#print axioms JsProof.Test262.AtomicAccess.run
#print axioms JsProof.Test262.AtomicAccess.Runs
#print axioms JsProof.Test262.AtomicAccess.traversal
#print axioms JsProof.Test262.AtomicAccess.run_iff
#print axioms JsProof.Test262.AtomicAccess.Runs.unique
#print axioms JsProof.Test262.AtomicAccess.Runs.complete
#print axioms JsProof.Test262.AtomicAccess.recordHooks
#print axioms JsProof.Test262.AtomicAccess.Runs.isolated
#print axioms JsProof.Test262.AtomicAccess.Read
#print axioms JsProof.Test262.AtomicAccess.part
#print axioms JsProof.Test262.AtomicAccess.lex
#print axioms JsProof.Test262.AtomicAccess.scanned
#print axioms JsProof.Test262.AtomicAccess.opName
#print axioms JsProof.Test262.AtomicAccess.operation_names
#print axioms JsProof.Test262.AtomicAccess.slotName
#print axioms JsProof.Test262.AtomicAccess.argument
#print axioms JsProof.Test262.AtomicAccess.arguments
#print axioms JsProof.Test262.AtomicAccess.prelude
#print axioms JsProof.Test262.AtomicAccess.assertion
#print axioms JsProof.Test262.AtomicAccess.varConst
#print axioms JsProof.Test262.AtomicAccess.varLetConst
#print axioms JsProof.Test262.AtomicAccess.nonView
#print axioms JsProof.Test262.AtomicAccess.passOnly
#print axioms JsProof.Test262.AtomicAccess.thrower
#print axioms JsProof.Test262.AtomicAccess.eight
#print axioms JsProof.Test262.AtomicAccess.filtered
#print axioms JsProof.Test262.AtomicAccess.loop
#print axioms JsProof.Test262.AtomicAccess.declaration
#print axioms JsProof.Test262.AtomicAccess.poisonTrial
#print axioms JsProof.Test262.AtomicAccess.poisoned
#print axioms JsProof.Test262.AtomicAccess.indexCalls
#print axioms JsProof.Test262.AtomicAccess.bufferSize
#print axioms JsProof.Test262.AtomicAccess.waitViews
#print axioms JsProof.Test262.AtomicAccess.constructorHead
#print axioms JsProof.Test262.AtomicAccess.selectViews
#print axioms JsProof.Test262.AtomicAccess.ordinaryViews
#print axioms JsProof.Test262.AtomicAccess.readProgram
#print axioms JsProof.Test262.AtomicAccess.parse
#print axioms JsProof.Test262.AtomicAccess.consumed
#print axioms JsProof.Test262.AtomicAccess.succeeds
#print axioms JsProof.Test262.AtomicAccess.check
#print axioms JsProof.Test262.AtomicAccess.Effects
#print axioms JsProof.Test262.AtomicAccess.succeeds_iff
#print axioms JsProof.Test262.AtomicAccess.check_iff
#print axioms JsProof.Test262.AtomicAccess.Pass
#print axioms JsProof.Test262.AtomicAccess.pass_both
#print axioms JsProof.Test262.AtomicAccess.pass_sloppy
#print axioms JsProof.Test262.AtomicAccess.pass_strict
#print axioms JsProof.Test262.AtomicAccess.replay
#print axioms JsProof.Test262.AtomicAccess.checkAs
#print axioms JsProof.Test262.AtomicAccess.PassAs
#print axioms JsProof.Test262.AtomicAccess.pass_as
#print axioms JsProof.Test262.AtomicAccess.PassAs.script
#print axioms JsProof.Test262.AtomicAccess.PassAs.observes
