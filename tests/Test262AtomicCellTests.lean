import Test262AtomicCell
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicCell.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p



def count (sharedFlag : Bool) (s : String) (n : Nat) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkAs sharedFlag p && p.probes == n

def sharedStart :=
  "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4));"
def namedStart :=
  "const buffer=new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4);const i32a=new Int32Array(buffer);"
def cmp (c x : String) := "assert.sameValue(" ++ c ++ "," ++ x ++ ",'observed');"
def sameZero (c x : String) := "assert(Object.is(" ++ c ++ "," ++ x ++ "),'negative zero');"
def sharedRun (op ret tail : String) :=
  sharedStart ++ "const a=0b1010;const b=0b0011;i32a[0]=a;" ++
  cmp ("Atomics." ++ op ++ "(i32a,0,b)") ret ++ cmp "i32a[0]" tail

example : count true (sharedRun "add" "10" "13") 2 = true := by kernel_rfl
example : count false (sharedRun "add" "10" "13") 2 = false := by kernel_rfl
example : test (sharedRun "and" "a" "2") = true := by kernel_rfl
example : test (sharedRun "or" "a" "11") = true := by kernel_rfl
example : test (sharedRun "xor" "a" "9") = true := by kernel_rfl
example : test (sharedRun "sub" "10" "7") = true := by kernel_rfl
example : test (sharedRun "exchange" "10" "3") = true := by kernel_rfl
example : test (sharedRun "store" "b" "3") = true := by kernel_rfl
example : test (sharedRun "store" "a" "3") = false := by kernel_rfl
example : test (sharedRun "and" "a" "11") = false := by kernel_rfl
example : test (sharedRun "notify" "a" "2") = false := by kernel_rfl
example : test (sharedRun "or" "missing" "11") = false := by kernel_rfl

def cas (old next : String) := namedStart ++ "i32a[0]=7;" ++
  cmp ("Atomics.compareExchange(i32a,0," ++ old ++ ",12)") "7" ++ cmp "i32a[0]" next
example : test (cas "7" "12") = true := by kernel_rfl
example : test (cas "6" "7") = true := by kernel_rfl
example : test (cas "6" "12") = false := by kernel_rfl
example : test (cas "7" "7") = false := by kernel_rfl

def fixZero (x : String) := sharedStart ++ sameZero "Atomics.store(i32a,0,-0)" x ++ cmp "i32a[0]" "0"
example : test (fixZero "+0") = true := by kernel_rfl
example : test (fixZero "-0") = false := by kernel_rfl

def binaryLoad (n : String) := sharedStart ++ "const newValue=" ++ n ++ ";i32a[0]=newValue;" ++
  cmp "Atomics.load(i32a,0)" "-2147483648"
example : test (binaryLoad "0b10000000000000000000000000000000") = true := by kernel_rfl
example : test (binaryLoad "0b10000000000000000000000000000002") = false := by kernel_rfl
example : test (binaryLoad "0b") = false := by kernel_rfl
example : test (binaryLoad "0b10000000000000000000000000000000n") = false := by kernel_rfl
example : test (binaryLoad "0b10000000000000000000000000000000" ++ "i32a[1]=3;") = false :=
  by kernel_rfl
example : test (binaryLoad "0b10000000000000000000000000000000" ++ "i32a[0]=3;") = false :=
  by kernel_rfl

def num (args : String) (line := " ") :=
  "testWithAtomicsFriendlyTypedArrayConstructors((TA,makeCtorArg)" ++ line ++
  "=>{const view=new TA(makeCtorArg(4));" ++ args ++ "},null,['immutable']);"
def big (args : String) (filter := ",null,null,['immutable']") :=
  "testWithBigIntTypedArrayConstructors((TA,makeCtorArg)=>{const buffer=makeCtorArg(4);" ++
  "const view=new TA(buffer);" ++ args ++ "}" ++ filter ++ ");"
def privateSteps := cmp "Atomics.store(view,0,10)" "10" ++
  cmp "Atomics.sub(view,0,10)" "10" ++ cmp "Atomics.load(view,0)" "0"

example : count false (num privateSteps) 144 = true := by kernel_rfl
example : count false (num privateSteps) 143 = false := by kernel_rfl
example : test (num privateSteps "\n") = false := by kernel_rfl
example : test (num (cmp "Atomics.load(view,0)" "0n")) = false := by kernel_rfl
example : test (num (cmp "Atomics.load(view,0,0)" "0")) = false := by kernel_rfl
example : test (num (cmp "Atomics.load(view,1)" "0")) = false := by kernel_rfl
example : test (num (cmp "Atomics.add(view,0,1n)" "0")) = false := by kernel_rfl
example : count false (big (cmp "Atomics.load(view,0)" "0n") "") 16 = true := by kernel_rfl
example : test (big (cmp "Atomics.load(view,0)" "0n") ",null,['immutable']") = false := by kernel_rfl
example : test (big (cmp "Atomics.load(view,0)" "0")) = false := by kernel_rfl
example : count false (big (cmp "Atomics.compareExchange(view,0,0n,10n)" "0n" ++
  cmp "Atomics.load(view,0)" "10n")) 32 = true := by kernel_rfl
example : test (num "") = false := by kernel_rfl

example : transfer .uint8 3 (.write true (.number 257)) =
    some ⟨.write,257,1⟩ := by kernel_rfl
example : transfer .int8 254 (.arithmetic false (.number 3)) =
    some ⟨.modify,-2,1⟩ := by kernel_rfl
example : transfer .uint8 0 (.arithmetic true (.number 3)) =
    some ⟨.modify,0,253⟩ := by kernel_rfl
example : transfer .bigUint64 3 (.compare (.big 4) (.big 7)) =
    some ⟨.read,3,3⟩ := by kernel_rfl
example : transfer .bigUint64 3 (.compare (.big 4) (.number 7)) =
    none := by kernel_rfl
example : transfer .bigUint64 3 (.compare (.big (2^64+3)) (.big (-1))) =
    some ⟨.modify,3,2^64-1⟩ := by kernel_rfl
example : transfer .int32 4 (.compare (.number 4) (.number 4)) =
    some ⟨.modify,4,4⟩ := by kernel_rfl

def exampleRecord : Record :=
  ⟨⟨.write true (.number 258),.same (.number 258)⟩,0,⟨.write,258,258⟩⟩

def lowByte (little : Bool) :=
  exampleRecord.commit (span .int16 little) Objects.DataViews.zeros 0 0

example : lowByte true = 2 := by kernel_rfl
example : lowByte false = 1 := by kernel_rfl
example : (events true .int16 (span .int16 true) [exampleRecord]).length = 1 := by kernel_rfl
example : (events false .int16 (span .int16 true) [exampleRecord]).length = 0 := by kernel_rfl


end JsProof.Test262.AtomicCell.Tests

#print axioms JsProof.Test262.AtomicCell.Bit
#print axioms JsProof.Test262.AtomicCell.Bit.boolean
#print axioms JsProof.Test262.AtomicCell.odd
#print axioms JsProof.Test262.AtomicCell.Bit.bits
#print axioms JsProof.Test262.AtomicCell.bit_small
#print axioms JsProof.Test262.AtomicCell.Bit.bits_bounded
#print axioms JsProof.Test262.AtomicCell.Bit.single
#print axioms JsProof.Test262.AtomicCell.Bit.apply
#print axioms JsProof.Test262.AtomicCell.Bit.each
#print axioms JsProof.Test262.AtomicCell.Bit.zip
#print axioms JsProof.Test262.AtomicCell.Bit.bounded
#print axioms JsProof.Test262.AtomicCell.byte_low
#print axioms JsProof.Test262.AtomicCell.Bit.shift
#print axioms JsProof.Test262.AtomicCell.Bit.nth
#print axioms JsProof.Test262.AtomicCell.Bit.bytewise
#print axioms JsProof.Test262.AtomicCell.Bit.stored
#print axioms JsProof.Test262.AtomicCell.Scalar
#print axioms JsProof.Test262.AtomicCell.Scalar.value
#print axioms JsProof.Test262.AtomicCell.fits
#print axioms JsProof.Test262.AtomicCell.integer
#print axioms JsProof.Test262.AtomicCell.checked_integer
#print axioms JsProof.Test262.AtomicCell.boxed_input
#print axioms JsProof.Test262.AtomicCell.boxed_encoded
#print axioms JsProof.Test262.AtomicCell.integer_encoded
#print axioms JsProof.Test262.AtomicCell.decoded
#print axioms JsProof.Test262.AtomicCell.byteEquality
#print axioms JsProof.Test262.AtomicCell.Motion
#print axioms JsProof.Test262.AtomicCell.Step
#print axioms JsProof.Test262.AtomicCell.Step.atomic
#print axioms JsProof.Test262.AtomicCell.Step.operation
#print axioms JsProof.Test262.AtomicCell.Reply
#print axioms JsProof.Test262.AtomicCell.delta
#print axioms JsProof.Test262.AtomicCell.transfer
#print axioms JsProof.Test262.AtomicCell.Transfer
#print axioms JsProof.Test262.AtomicCell.transfer_iff
#print axioms JsProof.Test262.AtomicCell.Transfer.bounded
#print axioms JsProof.Test262.AtomicCell.Transfer.previous
#print axioms JsProof.Test262.AtomicCell.Transfer.same_word
#print axioms JsProof.Test262.AtomicCell.Transfer.store
#print axioms JsProof.Test262.AtomicCell.Transfer.cas
#print axioms JsProof.Test262.AtomicCell.Claim
#print axioms JsProof.Test262.AtomicCell.Call
#print axioms JsProof.Test262.AtomicCell.expected
#print axioms JsProof.Test262.AtomicCell.expected_sound
#print axioms JsProof.Test262.AtomicCell.Claim.holds
#print axioms JsProof.Test262.AtomicCell.Claim.Observed
#print axioms JsProof.Test262.AtomicCell.Claim.observed
#print axioms JsProof.Test262.AtomicCell.Record
#print axioms JsProof.Test262.AtomicCell.Record.Checked
#print axioms JsProof.Test262.AtomicCell.Log
#print axioms JsProof.Test262.AtomicCell.execute
#print axioms JsProof.Test262.AtomicCell.Executes
#print axioms JsProof.Test262.AtomicCell.execute_iff
#print axioms JsProof.Test262.AtomicCell.Executes.sequence
#print axioms JsProof.Test262.AtomicCell.Executes.entry
#print axioms JsProof.Test262.AtomicCell.Executes.unique
#print axioms JsProof.Test262.AtomicCell.Order
#print axioms JsProof.Test262.AtomicCell.Event
#print axioms JsProof.Test262.AtomicCell.Record.event
#print axioms JsProof.Test262.AtomicCell.events
#print axioms JsProof.Test262.AtomicCell.events_count
#print axioms JsProof.Test262.AtomicCell.Record.sequential
#print axioms JsProof.Test262.AtomicCell.Record.modify
#print axioms JsProof.Test262.AtomicCell.Record.commit
#print axioms JsProof.Test262.AtomicCell.Record.framed
#print axioms JsProof.Test262.AtomicCell.Record.observes
#print axioms JsProof.Test262.AtomicCell.commit
#print axioms JsProof.Test262.AtomicCell.Serial
#print axioms JsProof.Test262.AtomicCell.Serial.exact
#print axioms JsProof.Test262.AtomicCell.Serial.deterministic
#print axioms JsProof.Test262.AtomicCell.Serial.frame
#print axioms JsProof.Test262.AtomicCell.Executes.realized
#print axioms JsProof.Test262.AtomicCell.Serial.replay
#print axioms JsProof.Test262.AtomicCell.Serial.claims
#print axioms JsProof.Test262.AtomicCell.Source
#print axioms JsProof.Test262.AtomicCell.Source.lanes
#print axioms JsProof.Test262.AtomicCell.Source.sharedStorage
#print axioms JsProof.Test262.AtomicCell.Source.factories
#print axioms JsProof.Test262.AtomicCell.factories
#print axioms JsProof.Test262.AtomicCell.source_count
#print axioms JsProof.Test262.AtomicCell.layout
#print axioms JsProof.Test262.AtomicCell.block
#print axioms JsProof.Test262.AtomicCell.span
#print axioms JsProof.Test262.AtomicCell.width
#print axioms JsProof.Test262.AtomicCell.four
#print axioms JsProof.Test262.AtomicCell.initialized
#print axioms JsProof.Test262.AtomicCell.configured
#print axioms JsProof.Test262.AtomicCell.lane
#print axioms JsProof.Test262.AtomicCell.lane_integer
#print axioms JsProof.Test262.AtomicCell.not_waiting
#print axioms JsProof.Test262.AtomicCell.accepted
#print axioms JsProof.Test262.AtomicCell.firstIndex
#print axioms JsProof.Test262.AtomicCell.accessible
#print axioms JsProof.Test262.AtomicCell.within
#print axioms JsProof.Test262.AtomicCell.Program
#print axioms JsProof.Test262.AtomicCell.Claim.asserted
#print axioms JsProof.Test262.AtomicCell.Program.probes
#print axioms JsProof.Test262.AtomicCell.Program.verify
#print axioms JsProof.Test262.AtomicCell.run
#print axioms JsProof.Test262.AtomicCell.Runs
#print axioms JsProof.Test262.AtomicCell.run_iff
#print axioms JsProof.Test262.AtomicCell.Witnessed
#print axioms JsProof.Test262.AtomicCell.Runs.memory
#print axioms JsProof.Test262.AtomicCell.Runs.start
#print axioms JsProof.Test262.AtomicCell.Witnessed.framed
#print axioms JsProof.Test262.AtomicCell.Witnessed.observed
#print axioms JsProof.Test262.AtomicCell.Witnessed.replay
#print axioms JsProof.Test262.AtomicCell.Witnessed.determinate
#print axioms JsProof.Test262.AtomicCell.Witnessed.event_count
#print axioms JsProof.Test262.AtomicCell.Exact
#print axioms JsProof.Test262.AtomicCell.fits_exact
#print axioms JsProof.Test262.AtomicCell.Transfer.arithmetic_bytes
#print axioms JsProof.Test262.AtomicCell.Transfer.bit_bytes
#print axioms JsProof.Test262.AtomicCell.Witnessed.operand
#print axioms JsProof.Test262.AtomicCell.Witnessed.unordered
#print axioms JsProof.Test262.AtomicCell.binary
#print axioms JsProof.Test262.AtomicCell.part
#print axioms JsProof.Test262.AtomicCell.lex
#print axioms JsProof.Test262.AtomicCell.scanned
#print axioms JsProof.Test262.AtomicCell.Env
#print axioms JsProof.Test262.AtomicCell.lookup
#print axioms JsProof.Test262.AtomicCell.term
#print axioms JsProof.Test262.AtomicCell.constants
#print axioms JsProof.Test262.AtomicCell.applyOp
#print axioms JsProof.Test262.AtomicCell.operands
#print axioms JsProof.Test262.AtomicCell.cell
#print axioms JsProof.Test262.AtomicCell.expression
#print axioms JsProof.Test262.AtomicCell.assertion
#print axioms JsProof.Test262.AtomicCell.code
#print axioms JsProof.Test262.AtomicCell.newTyped
#print axioms JsProof.Test262.AtomicCell.shared
#print axioms JsProof.Test262.AtomicCell.source
#print axioms JsProof.Test262.AtomicCell.createTyped
#print axioms JsProof.Test262.AtomicCell.closeHelper
#print axioms JsProof.Test262.AtomicCell.privateBuffer
#print axioms JsProof.Test262.AtomicCell.readProgram
#print axioms JsProof.Test262.AtomicCell.parse
#print axioms JsProof.Test262.AtomicCell.consumed
#print axioms JsProof.Test262.AtomicCell.succeeds
#print axioms JsProof.Test262.AtomicCell.check
#print axioms JsProof.Test262.AtomicCell.Effects
#print axioms JsProof.Test262.AtomicCell.succeeds_iff
#print axioms JsProof.Test262.AtomicCell.check_iff
#print axioms JsProof.Test262.AtomicCell.Pass
#print axioms JsProof.Test262.AtomicCell.pass_both
#print axioms JsProof.Test262.AtomicCell.pass_sloppy
#print axioms JsProof.Test262.AtomicCell.pass_strict
#print axioms JsProof.Test262.AtomicCell.replay
#print axioms JsProof.Test262.AtomicCell.checkAs
#print axioms JsProof.Test262.AtomicCell.PassAs
#print axioms JsProof.Test262.AtomicCell.pass_as
#print axioms JsProof.Test262.AtomicCell.PassAs.script
#print axioms JsProof.Test262.AtomicCell.PassAs.observes
