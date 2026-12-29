import Test262BufferProtect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferProtect.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers


open JsProof.Objects.Buffers.Lock

def source (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def accepts (s : String) (profile : Profile) : Bool := Id.run do
  let some p := source s | return false
  return approved profile p

def sample : String :=
  "var ab=new ArrayBuffer(2);assert.sameValue(ab.immutable,false);" ++
  "var iab=ab.transferToImmutable();assert.sameValue(iab.immutable,true);" ++
  "$DETACHBUFFER(ab);assert.sameValue(ab.immutable,false);"

def rejectFixed : String :=
  "var calls=[];var ab=(new ArrayBuffer(7)).transferToImmutable();" ++
  "assert.throws(TypeError,function(){ab.transferToFixedLength();});" ++
  "assert.throws(TypeError,function(){ab.transferToFixedLength({" ++
  "valueOf(){calls.push('newLength.valueOf');return 2;}});});" ++
  "assert.compareArray(calls,['newLength.valueOf']," ++
  "'Must read newLength before verifying mutability.');"

def tokenized (p : Program) : Runtime.Tokens :=
  (Read.terms p).map (fun l => ⟨l,false⟩)

def probe : Program := ⟨.reentry,6,3⟩
def attempt : Program := ⟨.denied .resize false,2,3⟩
def ordinary : Program := ⟨.denied .preserve true,5,4⟩

example : source sample = some ⟨.query false true false,2,0⟩ := by kernel_rfl
example : accepts sample .detached = true := by kernel_rfl
example : accepts sample .protect = false := by kernel_rfl
example : source rejectFixed = some ⟨.denied .fixed true,7,2⟩ := by kernel_rfl
example : accepts rejectFixed .protect = true := by kernel_rfl
#guard (source (sample ++ "ab.resize(0);")).isNone
#guard (source (sample.replace "$DETACHBUFFER(ab)" "$DETACHBUFFER(iab)")).isNone
#guard !(accepts (sample.replace "false" "true") .detached)
#guard (source (rejectFixed.replace "return 2" "return\n2")).isNone
#guard (source (rejectFixed.replace "TypeError" "RangeError")).isNone
#guard (source (rejectFixed.replace "newLength.valueOf" "length")).isNone
#guard !(accepts (rejectFixed.replace "['newLength.valueOf']" "[]") .protect)
#guard (source (rejectFixed.replace "before" "after")).isNone
#guard !(accepts (rejectFixed.replace "return 2" "return 65537") .protect)

example : parse (tokenized attempt) = some attempt := by kernel_rfl
example : parse (tokenized ordinary) = some ordinary := by kernel_rfl
example : parse (tokenized probe) = some probe := by kernel_rfl
example : approved .reentry probe = true := by kernel_rfl
example : approved .protect probe = false := by kernel_rfl
example : approved .protect attempt = true := by kernel_rfl
example : approved .protect ordinary = true := by kernel_rfl
example : approved .protect ⟨.denied .resize true,4,1⟩ = false := by kernel_rfl
example : approved .protect ⟨.denied .fixed false,4,1⟩ = false := by kernel_rfl
example : approved .protect ⟨.denied .preserve false,4,1⟩ = false := by kernel_rfl
example : approved .detached ⟨.query false true false,65537,0⟩ = false := by kernel_rfl
example : approved .reentry ⟨.reentry,65536,65536⟩ = true := by kernel_rfl
example : run false probe = some [.caught .detached empty [.valueOf],
    .caught .immutable (held 6) [.valueOf],.caught .detached empty [.valueOf,.detach]] :=
  by kernel_rfl
example : run true attempt =
    some [.caught .slot (held 2) [],.caught .slot (held 2) []] := by kernel_rfl
example : run false ordinary =
    some [.caught .immutable (held 5) [],.caught .immutable (held 5) [.valueOf]] :=
  by kernel_rfl

def abrupt : Convert Log :=
  fun _ s => some (.error (.raised (.primitive .null)),empty,s ++ [.valueOf,.detach])

example : transfer .immutable (raw 4) abrupt [] =
    some (⟨empty,.error (.raised (.primitive .null))⟩,[.valueOf,.detach]) := by kernel_rfl
example : transfer .immutable (raw 0) sameLength ([] : Log) =
    some (⟨empty,.ok (held 0)⟩,[]) := by kernel_rfl
example : transfer .immutable ⟨.shared 4 none,false⟩ abrupt [] =
    some (⟨⟨.shared 4 none,false⟩,.error .shared⟩,[]) := by kernel_rfl
example : detach empty = some empty := by kernel_rfl
example : detach (held 0) = none := by kernel_rfl
example : transfer .immutable empty (hook 0 false) [] =
    some (⟨empty,.error .detached⟩,[.valueOf]) := by kernel_rfl
example : transfer .immutable (held 2) (hook 0 false) [] =
    some (⟨held 2,.error .immutable⟩,[.valueOf]) := by kernel_rfl


end JsProof.Test262.BufferProtect.Tests

#print axioms JsProof.Objects.Buffers.Lock.Policy
#print axioms JsProof.Objects.Buffers.Lock.Policy.operation
#print axioms JsProof.Objects.Buffers.Lock.Fault
#print axioms JsProof.Objects.Buffers.Lock.detach
#print axioms JsProof.Objects.Buffers.Lock.detach_iff
#print axioms JsProof.Objects.Buffers.Lock.detached_again
#print axioms JsProof.Objects.Buffers.Lock.Answer
#print axioms JsProof.Objects.Buffers.Lock.returned
#print axioms JsProof.Objects.Buffers.Lock.commit
#print axioms JsProof.Objects.Buffers.Lock.Committed
#print axioms JsProof.Objects.Buffers.Lock.commit_iff
#print axioms JsProof.Objects.Buffers.Lock.Committed.frozen
#print axioms JsProof.Objects.Buffers.Lock.Committed.bytes
#print axioms JsProof.Objects.Buffers.Lock.Convert
#print axioms JsProof.Objects.Buffers.Lock.transfer
#print axioms JsProof.Objects.Buffers.Lock.Transferred
#print axioms JsProof.Objects.Buffers.Lock.start_iff
#print axioms JsProof.Objects.Buffers.Lock.transfer_iff
#print axioms JsProof.Objects.Buffers.Lock.detached_after_conversion
#print axioms JsProof.Objects.Buffers.Lock.locked_after_conversion
#print axioms JsProof.Objects.Buffers.Lock.abrupt_first
#print axioms JsProof.Objects.Buffers.Lock.sameLength
#print axioms JsProof.Objects.Buffers.Lock.first_freeze
#print axioms JsProof.Objects.Buffers.Lock.locked_legacy
#print axioms JsProof.Test262.BufferProtect.Effect
#print axioms JsProof.Test262.BufferProtect.Log
#print axioms JsProof.Test262.BufferProtect.Action
#print axioms JsProof.Test262.BufferProtect.Action.name
#print axioms JsProof.Test262.BufferProtect.raw
#print axioms JsProof.Test262.BufferProtect.held
#print axioms JsProof.Test262.BufferProtect.empty
#print axioms JsProof.Test262.BufferProtect.measured
#print axioms JsProof.Test262.BufferProtect.hook
#print axioms JsProof.Test262.BufferProtect.command
#print axioms JsProof.Test262.BufferProtect.first
#print axioms JsProof.Test262.BufferProtect.reason
#print axioms JsProof.Test262.BufferProtect.expected
#print axioms JsProof.Test262.BufferProtect.measured_small
#print axioms JsProof.Test262.BufferProtect.initial_rejection
#print axioms JsProof.Test262.BufferProtect.second_rejection
#print axioms JsProof.Test262.BufferProtect.rejects_after_value
#print axioms JsProof.Test262.BufferProtect.first_locked
#print axioms JsProof.Test262.BufferProtect.zero_resize
#print axioms JsProof.Test262.BufferProtect.Task
#print axioms JsProof.Test262.BufferProtect.Program
#print axioms JsProof.Test262.BufferProtect.Profile
#print axioms JsProof.Test262.BufferProtect.Program.profile
#print axioms JsProof.Test262.BufferProtect.Sample
#print axioms JsProof.Test262.BufferProtect.observe
#print axioms JsProof.Test262.BufferProtect.caught
#print axioms JsProof.Test262.BufferProtect.execute
#print axioms JsProof.Test262.BufferProtect.Program.transcript
#print axioms JsProof.Test262.BufferProtect.Program.asserted
#print axioms JsProof.Test262.BufferProtect.tests
#print axioms JsProof.Test262.BufferProtect.tests_iff
#print axioms JsProof.Test262.BufferProtect.execute_exact
#print axioms JsProof.Test262.BufferProtect.run
#print axioms JsProof.Test262.BufferProtect.Runs
#print axioms JsProof.Test262.BufferProtect.Runs.uniform
#print axioms JsProof.Test262.BufferProtect.Runs.observed
#print axioms JsProof.Test262.BufferProtect.run_iff
#print axioms JsProof.Test262.BufferProtect.lex
#print axioms JsProof.Test262.BufferProtect.Read.declare
#print axioms JsProof.Test262.BufferProtect.Read.alloc
#print axioms JsProof.Test262.BufferProtect.Read.freeze
#print axioms JsProof.Test262.BufferProtect.Read.locked
#print axioms JsProof.Test262.BufferProtect.Read.detach
#print axioms JsProof.Test262.BufferProtect.Read.read
#print axioms JsProof.Test262.BufferProtect.Read.compare
#print axioms JsProof.Test262.BufferProtect.Read.denied
#print axioms JsProof.Test262.BufferProtect.Read.during
#print axioms JsProof.Test262.BufferProtect.Read.reentry
#print axioms JsProof.Test262.BufferProtect.Read.terms
#print axioms JsProof.Test262.BufferProtect.Read.numbers
#print axioms JsProof.Test262.BufferProtect.Read.flags
#print axioms JsProof.Test262.BufferProtect.Read.action
#print axioms JsProof.Test262.BufferProtect.Read.logged
#print axioms JsProof.Test262.BufferProtect.Read.hint
#print axioms JsProof.Test262.BufferProtect.parse
#print axioms JsProof.Test262.BufferProtect.parsed
#print axioms JsProof.Test262.BufferProtect.succeeds
#print axioms JsProof.Test262.BufferProtect.check
#print axioms JsProof.Test262.BufferProtect.Effects
#print axioms JsProof.Test262.BufferProtect.succeeds_iff
#print axioms JsProof.Test262.BufferProtect.check_iff
#print axioms JsProof.Test262.BufferProtect.approved
#print axioms JsProof.Test262.BufferProtect.Verified
#print axioms JsProof.Test262.BufferProtect.verified
#print axioms JsProof.Test262.BufferProtect.Verified.replay
