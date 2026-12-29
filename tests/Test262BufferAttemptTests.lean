import Test262BufferAttempt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferAttempt.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Attempt

def trial (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def supports (s : String) (helper := false) := (trial s).any (approved helper)

def labels (method : String) := "assert.sameValue(typeof " ++ method ++ ",'function');"
def fails (code : String) :=
  "assert.throws(TypeError,function(){" ++ code ++ ";},'detected');"
def range (code : String) :=
  "assert.throws(RangeError,function(){" ++ code ++ ";});"
def ab := "ArrayBuffer.prototype."
def sab := "SharedArrayBuffer.prototype."
def obj (f : String) := labels f ++ fails (f ++ "()") ++ fails (f ++ ".call({})") ++
  fails (f ++ ".call([])")
def atom (f x : String) := fails (f ++ ".call(" ++ x ++ ")")
def prim (f n : String) := labels f ++ atom f "undefined" ++ atom f "null" ++
  atom f "true" ++ atom f "''" ++ "var symbol=Symbol();" ++ atom f "symbol" ++ atom f "1" ++ atom f n

example : supports (obj (ab ++ "transfer")) = true := by kernel_rfl
example : supports (prim (sab ++ "grow") "1n") = true := by kernel_rfl
#guard supports (obj (sab ++ "grow"))
#guard supports (obj (ab ++ "transferToFixedLength"))
#guard supports (obj (ab ++ "resize"))
#guard !supports (obj (sab ++ "resize"))
#guard !supports (prim (ab ++ "transfer") "1")
#guard !supports (prim (ab ++ "transfer") "1n0")
#guard !supports (prim (ab ++ "transfer") "1 n")
#guard !supports (prim (ab ++ "transfer") "1n.example")
#guard supports (prim (ab ++ "resize") "1n")
#guard !supports (prim (ab ++ "grow") "1n")
#guard supports "assert(Object.isExtensible(ArrayBuffer.prototype.transfer));"
#guard supports "assert(Object.isExtensible(SharedArrayBuffer.prototype.grow));"
#guard !supports "assert(Object.isExtensible(ArrayBuffer.prototype.grow));"

def standalone := "var ab=new ArrayBuffer(0);"
def movable := "var ab=new ArrayBuffer(4,{maxByteLength:4});"
def shared := "var ab=new SharedArrayBuffer(4,{maxByteLength:4});"
def unshared := "var sab=new SharedArrayBuffer(0);"
def transfer := "ab.transfer(9007199254740992)"
example : supports (standalone ++ range transfer) = true := by kernel_rfl
example : supports (shared ++ range "ab.grow(5)") = true := by kernel_rfl

#guard !supports (standalone ++ range "ab.transfer(9007199254740991)")
#guard !supports (standalone ++ range "ab.transfer(9007199254740992n)")
#guard !supports (standalone ++ range "ab.transfer(90071992547409920)")
#guard !supports (standalone ++ range "ab.transfer(9007199254740992.0)")
#guard !supports (standalone ++ fails transfer)
#guard supports (standalone ++ range "ab.transferToFixedLength(9007199254740992)")
#guard supports (movable ++ range "ab.resize(-1)")
#guard supports (shared ++ range "ab.grow(-1)")
#guard !supports (movable ++ range "ab.resize(4)")
#guard !supports (shared ++ range "ab.resize(5)")
#guard supports (unshared ++ atom (ab ++ "transfer") "sab")
#guard supports (standalone ++ atom (sab ++ "grow") "ab")
#guard !supports (standalone ++ atom (ab ++ "resize") "ab")
#guard !supports (unshared ++ atom (sab ++ "grow") "sab")

def introDetach (method : String) := labels (ab ++ method) ++
  "var ab=new ArrayBuffer(1);$DETACHBUFFER(ab);" ++ fails ("ab." ++ method ++ "()")
#guard supports (introDetach "resize") true
#guard supports (introDetach "transfer") true
#guard supports (introDetach "transferToFixedLength") true
#guard !supports (introDetach "resize")
#guard !supports (introDetach "grow") true

def item (k : String) (gap := " ") := k ++ ":function(){log.push('" ++ k ++ "');return" ++ gap ++ "{};}"
def logged (a : String) (gap := " ") :=
  "var log=[];var newLength={" ++ item "toString" gap ++ "," ++ item "valueOf" ++ "};" ++
  "var ab=new ArrayBuffer(0,{maxByteLength:4});" ++ fails "ab.resize(newLength)" ++
  "assert.sameValue(log.length,2);assert.sameValue(log[0],'" ++ a ++
  "');assert.sameValue(log[1],'toString');"

example : supports (logged "valueOf") = true := by kernel_rfl
#guard !supports (logged "toString")
#guard !supports (logged "valueOf" "\n")
#guard !supports (logged "valueOf" "/*\n*/")
#guard !supports (logged "valueOf" ++ "receiver();")

def detach := "$DETACHBUFFER(rab);"
def hook (during : Bool) (gap := "") :=
  "{const rab=new ArrayBuffer(64,{maxByteLength:1024});" ++
  (if during then "" else detach) ++ "let called=false;assert.throws(TypeError,()" ++ gap ++
  "=>rab.resize({valueOf(){" ++ (if during then detach else "") ++
  "called=true;}}));assert(called);}"
def reentryText := hook true ++ hook false
example : supports reentryText true = true := by kernel_rfl
example : (trial reentryText).bind (run false) = some reentered := by kernel_rfl
#guard !supports reentryText
#guard !supports (hook true ++ hook true) true
#guard !supports (hook false ++ hook true) true
#guard !supports (hook true "\n" ++ hook false) true

def fixed (n : String) :=
  "ab=new SharedArrayBuffer(4);" ++ fails ("ab.grow(" ++ n ++ ")")
def repeated := "var ab;" ++ labels (sab ++ "grow") ++ fixed "0" ++ fixed "3" ++ fixed "4"
#guard supports (repeated ++ fixed "5")
#guard !supports repeated
#guard !supports (repeated ++ fixed "6")

example : attempt .resize (some (.detached (some 128))) (.number (-1)) =
    some ⟨.index,some (.detached (some 128)),[]⟩ := by kernel_rfl
example : attempt .grow (some (.array 8 (some 8))) .hostile =
    some ⟨.shared,some (.array 8 (some 8)),[]⟩ := by kernel_rfl
example : attempt .resize (some (.detached none)) .hostile =
    some ⟨.slot,some (.detached none),[]⟩ := by kernel_rfl
example : attempt (.move .transfer) (some (.array 2 (some 2))) (.number 3) =
    some ⟨.limit,some (.array 2 (some 2)),[]⟩ := by kernel_rfl
example : attempt (.move .fixed) (some (.array 2 (some 2))) (.number 3) =
    some ⟨.ready 3,some (.array 2 (some 2)),[]⟩ := by kernel_rfl
example : attempt .grow (some (.shared 4 (some 5))) (.number 3) =
    some ⟨.shrink,some (.shared 4 (some 5)),[]⟩ := by kernel_rfl


end JsProof.Test262.BufferAttempt.Tests

#print axioms JsProof.Objects.Buffers.Attempt.Argument
#print axioms JsProof.Objects.Buffers.Attempt.Event
#print axioms JsProof.Objects.Buffers.Attempt.State
#print axioms JsProof.Objects.Buffers.Attempt.Argument.value
#print axioms JsProof.Objects.Buffers.Attempt.Argument.object
#print axioms JsProof.Objects.Buffers.Attempt.heap
#print axioms JsProof.Objects.Buffers.Attempt.invoke
#print axioms JsProof.Objects.Buffers.Attempt.ops
#print axioms JsProof.Objects.Buffers.Attempt.convert
#print axioms JsProof.Objects.Buffers.Attempt.converted
#print axioms JsProof.Objects.Buffers.Attempt.ordered
#print axioms JsProof.Objects.Buffers.Attempt.reentered
#print axioms JsProof.Objects.Buffers.Attempt.already
#print axioms JsProof.Objects.Buffers.Attempt.Operation
#print axioms JsProof.Objects.Buffers.Attempt.Operation.name
#print axioms JsProof.Objects.Buffers.Attempt.Operation.shared
#print axioms JsProof.Objects.Buffers.Attempt.Operation.needsLimit
#print axioms JsProof.Objects.Buffers.Attempt.Operation.keepsLimit
#print axioms JsProof.Objects.Buffers.Attempt.Status
#print axioms JsProof.Objects.Buffers.Attempt.Phase
#print axioms JsProof.Objects.Buffers.Attempt.Phase.status
#print axioms JsProof.Objects.Buffers.Attempt.Report
#print axioms JsProof.Objects.Buffers.Attempt.Operation.gate
#print axioms JsProof.Objects.Buffers.Attempt.decideSize
#print axioms JsProof.Objects.Buffers.Attempt.post
#print axioms JsProof.Objects.Buffers.Attempt.finish
#print axioms JsProof.Objects.Buffers.Attempt.attempt
#print axioms JsProof.Objects.Buffers.Attempt.Attempted
#print axioms JsProof.Objects.Buffers.Attempt.attempted_iff
#print axioms JsProof.Objects.Buffers.Attempt.no_conversion
#print axioms JsProof.Objects.Buffers.Attempt.poison
#print axioms JsProof.Objects.Buffers.Attempt.hooks_preserved
#print axioms JsProof.Objects.Buffers.Attempt.no_maximum
#print axioms JsProof.Objects.Buffers.Attempt.too_large
#print axioms JsProof.Objects.Buffers.Attempt.below_zero
#print axioms JsProof.Test262.BufferAttempt.delimiter
#print axioms JsProof.Test262.BufferAttempt.extra
#print axioms JsProof.Test262.BufferAttempt.scan
#print axioms JsProof.Test262.BufferAttempt.lex
#print axioms JsProof.Test262.BufferAttempt.Scanned
#print axioms JsProof.Test262.BufferAttempt.scan_sound
#print axioms JsProof.Test262.BufferAttempt.scanned
#print axioms JsProof.Test262.BufferAttempt.ctor
#print axioms JsProof.Test262.BufferAttempt.methodKey
#print axioms JsProof.Test262.BufferAttempt.methodHeap
#print axioms JsProof.Test262.BufferAttempt.inert
#print axioms JsProof.Test262.BufferAttempt.builtin
#print axioms JsProof.Test262.BufferAttempt.available
#print axioms JsProof.Test262.BufferAttempt.extensible
#print axioms JsProof.Test262.BufferAttempt.intrinsic
#print axioms JsProof.Test262.BufferAttempt.Scenario
#print axioms JsProof.Test262.BufferAttempt.Program
#print axioms JsProof.Test262.BufferAttempt.Program.detachments
#print axioms JsProof.Test262.BufferAttempt.Case
#print axioms JsProof.Test262.BufferAttempt.Case.slots
#print axioms JsProof.Test262.BufferAttempt.primitiveValues
#print axioms JsProof.Test262.BufferAttempt.absent
#print axioms JsProof.Test262.BufferAttempt.receiver
#print axioms JsProof.Test262.BufferAttempt.block
#print axioms JsProof.Test262.BufferAttempt.fixedSizes
#print axioms JsProof.Test262.BufferAttempt.Program.calls
#print axioms JsProof.Test262.BufferAttempt.detached_inputs
#print axioms JsProof.Test262.BufferAttempt.Read.method
#print axioms JsProof.Test262.BufferAttempt.Read.declaration
#print axioms JsProof.Test262.BufferAttempt.Read.isFunction
#print axioms JsProof.Test262.BufferAttempt.Read.isExtensible
#print axioms JsProof.Test262.BufferAttempt.Read.badCall
#print axioms JsProof.Test262.BufferAttempt.Read.objects
#print axioms JsProof.Test262.BufferAttempt.Read.primitives
#print axioms JsProof.Test262.BufferAttempt.Read.detach
#print axioms JsProof.Test262.BufferAttempt.Read.use
#print axioms JsProof.Test262.BufferAttempt.Read.detached
#print axioms JsProof.Test262.BufferAttempt.Read.afterType
#print axioms JsProof.Test262.BufferAttempt.Read.other
#print axioms JsProof.Test262.BufferAttempt.Read.wrongSize
#print axioms JsProof.Test262.BufferAttempt.Read.fixed
#print axioms JsProof.Test262.BufferAttempt.Read.range
#print axioms JsProof.Test262.BufferAttempt.Read.emit
#print axioms JsProof.Test262.BufferAttempt.Read.logEntry
#print axioms JsProof.Test262.BufferAttempt.Read.hostile
#print axioms JsProof.Test262.BufferAttempt.Read.hook
#print axioms JsProof.Test262.BufferAttempt.Read.reenter
#print axioms JsProof.Test262.BufferAttempt.Read.readOp
#print axioms JsProof.Test262.BufferAttempt.parse
#print axioms JsProof.Test262.BufferAttempt.caseRun
#print axioms JsProof.Test262.BufferAttempt.Matched
#print axioms JsProof.Test262.BufferAttempt.caseRun_iff
#print axioms JsProof.Test262.BufferAttempt.report
#print axioms JsProof.Test262.BufferAttempt.Reported
#print axioms JsProof.Test262.BufferAttempt.Reported.done
#print axioms JsProof.Test262.BufferAttempt.report_iff
#print axioms JsProof.Test262.BufferAttempt.Reported.count
#print axioms JsProof.Test262.BufferAttempt.requirement
#print axioms JsProof.Test262.BufferAttempt.run
#print axioms JsProof.Test262.BufferAttempt.Runs
#print axioms JsProof.Test262.BufferAttempt.run_iff
#print axioms JsProof.Test262.BufferAttempt.Runs.same
#print axioms JsProof.Test262.BufferAttempt.reentered
#print axioms JsProof.Test262.BufferAttempt.reentry
#print axioms JsProof.Test262.BufferAttempt.reentry_only
#print axioms JsProof.Test262.BufferAttempt.hostile_order
#print axioms JsProof.Test262.BufferAttempt.succeeds
#print axioms JsProof.Test262.BufferAttempt.check
#print axioms JsProof.Test262.BufferAttempt.Effects
#print axioms JsProof.Test262.BufferAttempt.succeeds_iff
#print axioms JsProof.Test262.BufferAttempt.check_iff
#print axioms JsProof.Test262.BufferAttempt.Pass
#print axioms JsProof.Test262.BufferAttempt.pass_both
#print axioms JsProof.Test262.BufferAttempt.pass_sloppy
#print axioms JsProof.Test262.BufferAttempt.pass_strict
#print axioms JsProof.Test262.BufferAttempt.replay
#print axioms JsProof.Test262.BufferAttempt.approved
#print axioms JsProof.Test262.BufferAttempt.Verified
#print axioms JsProof.Test262.BufferAttempt.verified
#print axioms JsProof.Test262.BufferAttempt.Verified.replay
