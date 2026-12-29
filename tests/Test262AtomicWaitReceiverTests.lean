import Test262AtomicWaitReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicWaitReceiver.Tests

def test (s : String) (detach := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkAs detach p





def poison := "var poisoned={valueOf(){throw new Test262Error('should not evaluate this code');}};"

def banner := "assert.sameValue(typeof Atomics.waitAsync,'function'," ++
  "'The value of `typeof Atomics.waitAsync` is \"function\"');"

def intro (receiver := "i64a") (kind := "BigInt64Array") (shared := false) :=
  let b := if shared then "SharedArrayBuffer" else "ArrayBuffer"
  "const " ++ receiver ++ "=new " ++ kind ++ "(new " ++ b ++ "(" ++
    kind ++ ".BYTES_PER_ELEMENT*4));" ++ poison

def probe (op actual args : String) (setup := "") (msg := "") :=
  "assert.throws(TypeError,()=>{" ++ setup ++ "Atomics." ++ op ++ "(" ++ actual ++
  "," ++ args ++ ");}" ++ msg ++ ");"

def asyncProbe (actual args : String) :=
  probe "waitAsync" actual args "" (",'`Atomics.waitAsync(" ++ actual ++ ", " ++ args ++
    ")` throws a TypeError exception'")

def transfer (source := "i64a") (afterThrow := " ") (expr := "error.message") :=
  "try{$DETACHBUFFER(" ++ source ++ ".buffer);}catch(error){throw" ++ afterThrow ++
    "new Test262Error(`An unexpected error occurred when detaching ArrayBuffer: $" ++
    "{" ++ expr ++ "}`);}"

def args := "poisoned, poisoned, poisoned"

example : test (intro ++ transfer ++ probe "notify" "i64a" "poisoned,poisoned") true = true :=
  by kernel_rfl
example : test (intro ++ transfer ++ probe "notify" "i64a" "poisoned,poisoned") = false :=
  by kernel_rfl
example : test (intro ++ probe "notify" "i64a" "poisoned,poisoned") true = false := by kernel_rfl
example : test (intro ++ probe "notify" "i64a" "poisoned,poisoned") = false := by kernel_rfl
example : test (intro ++ transfer "i32a" ++ probe "wait" "i64a" args) true = false := by kernel_rfl
example : test (intro ++ transfer "i64a" "\n" ++ probe "wait" "i64a" args) true = false :=
  by kernel_rfl
example : test (intro ++ transfer "i64a" " " "foo.message" ++ probe "wait" "i64a" args) true =
  false := by kernel_rfl
example : test (intro "i64a" "BigInt64Array" true ++ transfer ++ probe "wait" "i64a" args) true =
  false := by kernel_rfl
example : test (banner ++ intro ++ transfer ++ asyncProbe "i64a" args) true = true := by kernel_rfl

example : test (intro "i64a" "BigUint64Array" true ++ probe "wait" "i64a" "0,0") = true :=
  by kernel_rfl
example : test (intro "i64a" "BigInt64Array" true ++ probe "wait" "i64a" "0,0") = false :=
  by kernel_rfl
example : test (intro "i64a" "BigUint64Array" true ++ probe "wait" "i64a" "0,0n,0") = true :=
  by kernel_rfl
example : test (poison ++ probe "wait" "{}" "0,0n,0" ++ probe "wait" "null" args) = true :=
  by kernel_rfl
example : test (poison ++ probe "wait" "view" args) = false := by kernel_rfl
example : test (poison ++ probe "wait" "new Uint16Array(sab)" args) = false := by kernel_rfl
example : test (poison ++ probe "load" "{}" "0,0") = false := by kernel_rfl
example : test (poison ++ probe "notify" "i32a" "0,0") = false := by kernel_rfl
example : test (poison ++ probe "notify" "Number.NEGATIVE_INFINITY" args ++ "more();") = false :=
  by kernel_rfl
example : test (banner ++ poison ++ asyncProbe "Symbol(\"***symbol***\")" args) = true :=
  by kernel_rfl
example : test (banner ++ poison ++ probe "waitAsync" "true" args "" ",'bogus'") = false :=
  by kernel_rfl

def shared := "const sab=new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4);" ++ poison
def localView (cls := "Int32Array") (n := "4") :=
  "const view=new " ++ cls ++ "(new SharedArrayBuffer(" ++ cls ++ ".BYTES_PER_ELEMENT*" ++ n ++ "));"

example : test (shared ++ probe "notify" "new Uint8ClampedArray(sab)" "0,0") = true :=
  by kernel_rfl
example : test (shared ++ probe "notify" "new Int32Array(sab)" "0,0") = false := by kernel_rfl
example : test (shared ++ probe "notify" "new Int16Array(nonsab)" "0,0") = false := by kernel_rfl
example : test (poison ++ probe "notify" "new Uint32Array()" "0,0" localView) = true := by kernel_rfl
example : test (poison ++ probe "notify" "view" "0,0" localView) = false := by kernel_rfl

def half := "if(typeof Float16Array!=='undefined'){" ++
  probe "wait" "view" args (localView "Float16Array" "2") ++ "}"

example : test (poison ++ half ++ probe "wait" "view" args (localView "Int8Array")) = true :=
  by kernel_rfl
example : test (poison ++ half) = false := by kernel_rfl
example : test (poison ++ probe "wait" "view" args (localView "Float16Array" "2")) = false :=
  by kernel_rfl


end JsProof.Test262.AtomicWaitReceiver.Tests

#print axioms JsProof.Test262.AtomicWaitReceiver.Name
#print axioms JsProof.Test262.AtomicWaitReceiver.Name.label
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec.fixed
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec.layout
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec.slots
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec.target
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec.live
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec.detached
#print axioms JsProof.Test262.AtomicWaitReceiver.Setup
#print axioms JsProof.Test262.AtomicWaitReceiver.Context
#print axioms JsProof.Test262.AtomicWaitReceiver.Context.ready
#print axioms JsProof.Test262.AtomicWaitReceiver.Transfer
#print axioms JsProof.Test262.AtomicWaitReceiver.Context.transfer
#print axioms JsProof.Test262.AtomicWaitReceiver.backed
#print axioms JsProof.Test262.AtomicWaitReceiver.capacity
#print axioms JsProof.Test262.AtomicWaitReceiver.denied
#print axioms JsProof.Test262.AtomicWaitReceiver.Bare
#print axioms JsProof.Test262.AtomicWaitReceiver.Bare.label
#print axioms JsProof.Test262.AtomicWaitReceiver.Receiver
#print axioms JsProof.Test262.AtomicWaitReceiver.Receiver.label
#print axioms JsProof.Test262.AtomicWaitReceiver.Actual
#print axioms JsProof.Test262.AtomicWaitReceiver.Actual.target
#print axioms JsProof.Test262.AtomicWaitReceiver.Receiver.resolve
#print axioms JsProof.Test262.AtomicWaitReceiver.resolves
#print axioms JsProof.Test262.AtomicWaitReceiver.unchanged_view
#print axioms JsProof.Test262.AtomicWaitReceiver.Actual.Reason
#print axioms JsProof.Test262.AtomicWaitReceiver.reason_iff
#print axioms JsProof.Test262.AtomicWaitReceiver.Actual.stops
#print axioms JsProof.Test262.AtomicWaitReceiver.Payload
#print axioms JsProof.Test262.AtomicWaitReceiver.Payload.arguments
#print axioms JsProof.Test262.AtomicWaitReceiver.bound
#print axioms JsProof.Test262.AtomicWaitReceiver.Payload.label
#print axioms JsProof.Test262.AtomicWaitReceiver.ArraySpec.label
#print axioms JsProof.Test262.AtomicWaitReceiver.Probe
#print axioms JsProof.Test262.AtomicWaitReceiver.Probe.label
#print axioms JsProof.Test262.AtomicWaitReceiver.Probe.valid
#print axioms JsProof.Test262.AtomicWaitReceiver.Probe.check
#print axioms JsProof.Test262.AtomicWaitReceiver.Probe.Denied
#print axioms JsProof.Test262.AtomicWaitReceiver.Probe.valid_op
#print axioms JsProof.Test262.AtomicWaitReceiver.check_iff_denied
#print axioms JsProof.Test262.AtomicWaitReceiver.Probe.Denied.early
#print axioms JsProof.Test262.AtomicWaitReceiver.Program
#print axioms JsProof.Test262.AtomicWaitReceiver.Program.active
#print axioms JsProof.Test262.AtomicWaitReceiver.Program.count
#print axioms JsProof.Test262.AtomicWaitReceiver.Program.prepared
#print axioms JsProof.Test262.AtomicWaitReceiver.visit
#print axioms JsProof.Test262.AtomicWaitReceiver.rejected_list
#print axioms JsProof.Test262.AtomicWaitReceiver.run
#print axioms JsProof.Test262.AtomicWaitReceiver.Runs
#print axioms JsProof.Test262.AtomicWaitReceiver.run_iff
#print axioms JsProof.Test262.AtomicWaitReceiver.Runs.ordered
#print axioms JsProof.Test262.AtomicWaitReceiver.Runs.transfer
#print axioms JsProof.Test262.AtomicWaitReceiver.lex
#print axioms JsProof.Test262.AtomicWaitReceiver.scanned
#print axioms JsProof.Test262.AtomicWaitReceiver.viewName
#print axioms JsProof.Test262.AtomicWaitReceiver.typed
#print axioms JsProof.Test262.AtomicWaitReceiver.scale
#print axioms JsProof.Test262.AtomicWaitReceiver.size
#print axioms JsProof.Test262.AtomicWaitReceiver.arraySpec
#print axioms JsProof.Test262.AtomicWaitReceiver.storage
#print axioms JsProof.Test262.AtomicWaitReceiver.readDetach
#print axioms JsProof.Test262.AtomicWaitReceiver.readContext
#print axioms JsProof.Test262.AtomicWaitReceiver.conditional
#print axioms JsProof.Test262.AtomicWaitReceiver.localArray
#print axioms JsProof.Test262.AtomicWaitReceiver.receiver
#print axioms JsProof.Test262.AtomicWaitReceiver.payload
#print axioms JsProof.Test262.AtomicWaitReceiver.probe
#print axioms JsProof.Test262.AtomicWaitReceiver.probes
#print axioms JsProof.Test262.AtomicWaitReceiver.readProgram
#print axioms JsProof.Test262.AtomicWaitReceiver.parse
#print axioms JsProof.Test262.AtomicWaitReceiver.consumed
#print axioms JsProof.Test262.AtomicWaitReceiver.succeeds
#print axioms JsProof.Test262.AtomicWaitReceiver.check
#print axioms JsProof.Test262.AtomicWaitReceiver.Effects
#print axioms JsProof.Test262.AtomicWaitReceiver.succeeds_iff
#print axioms JsProof.Test262.AtomicWaitReceiver.check_iff
#print axioms JsProof.Test262.AtomicWaitReceiver.Pass
#print axioms JsProof.Test262.AtomicWaitReceiver.pass_both
#print axioms JsProof.Test262.AtomicWaitReceiver.pass_sloppy
#print axioms JsProof.Test262.AtomicWaitReceiver.pass_strict
#print axioms JsProof.Test262.AtomicWaitReceiver.replay
#print axioms JsProof.Test262.AtomicWaitReceiver.checkAs
#print axioms JsProof.Test262.AtomicWaitReceiver.PassAs
#print axioms JsProof.Test262.AtomicWaitReceiver.pass_as
#print axioms JsProof.Test262.AtomicWaitReceiver.PassAs.observes
