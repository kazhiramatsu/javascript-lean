import Test262AtomicSuspend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicSuspend.Tests


def test (worker : Bool) (s : String) :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse worker ts with
    | none => false
    | some p => check worker p

def agent := "$262.agent."
def array := "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4));"
def defn (key rhs : String) :=
  let member := if key == "toPrimitive" then "[Symbol.toPrimitive]" else key
  "const " ++ key ++ "={" ++ member ++ ":function(){return " ++ rhs ++ ";}};"
def pair (value : String) := defn "valueOf" value ++ defn "toPrimitive" value
def triple := defn "valueOf" "0" ++ defn "toString" "'0'" ++ defn "toPrimitive" "0"
def wait (value : String) := "Atomics.wait(i32a,0,0," ++ value ++ ")"
def same (expr : String) := "assert.sameValue(" ++ expr ++ ",'timed-out','pass');"
def direct (x : String) := same (wait x)
def main (x : String) :=
  array ++ pair x ++ direct x ++ direct "valueOf" ++ direct "toPrimitive"
def object := array ++ triple ++ direct "valueOf" ++ direct "toString" ++ direct "toPrimitive"
def toBig (s : String) :=
  let x := (s.replace "Int32Array" "BigInt64Array").replace "i32a" "i64a"
  ((x.replace "0,0," "0,0n,").replace "},1)" "},1n)").replace "RUNNING,1)" "RUNNING,1n)"
def send (x : String) := agent ++ "report(" ++ x ++ ");"
def assign (key value : String) := "const status" ++ key ++ "=" ++ wait value ++ ";"
def series (x y z : String) := assign "1" x ++ assign "2" y ++ assign "3" z ++
    send "status1" ++ send "status2" ++ send "status3"
def start (defs body : String) :=
  "const RUNNING=1;" ++ agent ++ "start(`" ++ defs ++ agent ++
  "receiveBroadcast(function(sab){const i32a=new Int32Array(sab);" ++
  "Atomics.add(i32a,${RUNNING},1);" ++ body ++ agent ++ "leaving();});`);"
def after (n : Nat) := agent ++ "safeBroadcast(i32a);" ++ agent ++ "waitUntil(i32a,RUNNING,1);" ++
  agent ++ "tryYield();" ++ String.join (List.replicate n (same (agent ++ "getReport()"))) ++
  "assert.sameValue(Atomics.notify(i32a,0),0,'empty');"
def old (x : String) := start (pair x) (series x "valueOf" "toPrimitive") ++ array ++ after 3
def fallback := start triple (series "valueOf" "toString" "toPrimitive") ++ array ++ after 3
def negative := (start "" (send (wait "-5"))).replace "const i32a" "var i32a" ++ array ++ after 1
def big := toBig (array ++ start (pair "false") (series "false" "valueOf" "toPrimitive") ++ after 3)
def bigMinus := toBig (array ++ start "" (send (wait "-5")) ++ after 1)

#guard test false (main "false")
#guard test false (main "true")
#guard test false (main "null")
#guard test false object
#guard test false (array ++ direct "-1")
#guard test false (toBig (main "false"))
#guard test false (toBig (array ++ direct "-1"))
#guard test true (old "false")
#guard test true (old "true")
#guard test true (old "null")
#guard test true fallback
#guard test true negative
#guard test true big
#guard test true bigMinus
#guard !test false (old "true")
#guard !test true (main "true")
#guard !test true (negative.replace "-5" "undefined")
#guard !test true (negative.replace "0,'empty'" "1,'empty'")
#guard !test true (big.replace "1n" "1")
#guard !test true (big.replace "0n" "0")
#guard !test true (big.replace "${RUNNING}" "${TIMEOUT}")
#guard !test true (big.replace "report(status2)" "report(status3)")
#guard !test true (big.replace "leaving();" "leaving();other();")
#guard !test true (big.replace (toBig (after 3)) (toBig (after 2)))
#guard !test true (big.replace "tryYield();" "")
#guard !test true (big.replace "Atomics.wait(" "Atomics.waitAsync(")
#guard !test false (array ++ direct "valueOf")
#guard !test false (array ++ direct "toPrimitive")
#guard !test false (array ++ direct "toString")
#guard !test false array
#guard !test false (object.replace "return 0" "return\n0")
#guard !test false (object.replace "return 0" "return/*\n*/0")
#guard !test false (object.replace "toString:function" "valueOf:function")
#guard !test false (object.replace "Symbol.toPrimitive" "Symbol.iterator")
#guard !test false (object.replace "timed-out" "ok")
#guard !test false (object.replace "timed-out" "not-equal")
#guard !test false (object ++ "void 0;")
#guard !test false (main "undefined")
#guard !test true (old "Infinity")

example : resume2023 7 (admit 7 [.blocking 8,.blocking 3]) false =
    some (timed,[.blocking 8,.blocking 3]) := by kernel_rfl
example : syncTail2025 (admit 7 []) = (notified,[.blocking 7]) := by kernel_rfl
example : resume2023 7 (admit 7 []) true = none := by kernel_rfl
example : resume2023 7 ⟨[],notified⟩ true = some (notified,[]) := by kernel_rfl
example : finish2023 5 [] 1 0 .zero = some (mismatch,[]) := by kernel_rfl
example : finish2023 5 [] 0 0 .one = some (timed,[]) := by kernel_rfl
example : convert {} (.name .valueOf) = none := by kernel_rfl
example : convert {toString := some .stringZero} (.name .toString) =
    some (.stringZero,[.inherited,.toString]) := by kernel_rfl
example : numeric Atom.on.value = some (.ofNat 1) := by kernel_rfl
example : numeric Atom.stringZero.value = some .posZero := by kernel_rfl
example : evaluate {} [.literal .minusFive,.literal .nil] =
    some [⟨.minusFive,[]⟩,⟨.nil,[]⟩] := by kernel_rfl


end JsProof.Test262.AtomicSuspend.Tests

#print axioms JsProof.Test262.AtomicSuspend.timed
#print axioms JsProof.Test262.AtomicSuspend.notified
#print axioms JsProof.Test262.AtomicSuspend.mismatch
#print axioms JsProof.Test262.AtomicSuspend.Finite
#print axioms JsProof.Test262.AtomicSuspend.Finite.clamped
#print axioms JsProof.Test262.AtomicSuspend.Parked
#print axioms JsProof.Test262.AtomicSuspend.admit
#print axioms JsProof.Test262.AtomicSuspend.remove
#print axioms JsProof.Test262.AtomicSuspend.removeOwn
#print axioms JsProof.Test262.AtomicSuspend.resume2023
#print axioms JsProof.Test262.AtomicSuspend.syncTail2025
#print axioms JsProof.Test262.AtomicSuspend.expiration
#print axioms JsProof.Test262.AtomicSuspend.wake
#print axioms JsProof.Test262.AtomicSuspend.editionGap
#print axioms JsProof.Test262.AtomicSuspend.finish2023
#print axioms JsProof.Test262.AtomicSuspend.noNotify
#print axioms JsProof.Test262.AtomicSuspend.cannotNotify
#print axioms JsProof.Test262.AtomicSuspend.Atom
#print axioms JsProof.Test262.AtomicSuspend.Atom.value
#print axioms JsProof.Test262.AtomicSuspend.Atom.delay
#print axioms JsProof.Test262.AtomicSuspend.numeric
#print axioms JsProof.Test262.AtomicSuspend.finite
#print axioms JsProof.Test262.AtomicSuspend.Method
#print axioms JsProof.Test262.AtomicSuspend.Log
#print axioms JsProof.Test262.AtomicSuspend.Trace
#print axioms JsProof.Test262.AtomicSuspend.heap
#print axioms JsProof.Test262.AtomicSuspend.methodId
#print axioms JsProof.Test262.AtomicSuspend.dispatch
#print axioms JsProof.Test262.AtomicSuspend.note
#print axioms JsProof.Test262.AtomicSuspend.operations
#print axioms JsProof.Test262.AtomicSuspend.method_trace
#print axioms JsProof.Test262.AtomicSuspend.Bindings
#print axioms JsProof.Test262.AtomicSuspend.Bindings.find
#print axioms JsProof.Test262.AtomicSuspend.Arg
#print axioms JsProof.Test262.AtomicSuspend.convert
#print axioms JsProof.Test262.AtomicSuspend.Coerced
#print axioms JsProof.Test262.AtomicSuspend.convert_iff
#print axioms JsProof.Test262.AtomicSuspend.Evaluated
#print axioms JsProof.Test262.AtomicSuspend.evaluate
#print axioms JsProof.Test262.AtomicSuspend.Evaluates
#print axioms JsProof.Test262.AtomicSuspend.evaluate_iff
#print axioms JsProof.Test262.AtomicSuspend.Evaluates.unique
#print axioms JsProof.Test262.AtomicSuspend.Evaluates.size
#print axioms JsProof.Test262.AtomicSuspend.messages
#print axioms JsProof.Test262.AtomicSuspend.Waits
#print axioms JsProof.Test262.AtomicSuspend.waited
#print axioms JsProof.Test262.AtomicSuspend.Waits.unique
#print axioms JsProof.Test262.AtomicSuspend.Waits.original
#print axioms JsProof.Test262.AtomicSuspend.Waits.zero
#print axioms JsProof.Test262.AtomicSuspend.Waits.first
#print axioms JsProof.Test262.AtomicSuspend.reads
#print axioms JsProof.Test262.AtomicSuspend.serial
#print axioms JsProof.Test262.AtomicSuspend.Addressed
#print axioms JsProof.Test262.AtomicSuspend.accessible
#print axioms JsProof.Test262.AtomicSuspend.Joint
#print axioms JsProof.Test262.AtomicSuspend.intervening
#print axioms JsProof.Test262.AtomicSuspend.afterMark
#print axioms JsProof.Test262.AtomicSuspend.merge_tail
#print axioms JsProof.Test262.AtomicSuspend.projected
#print axioms JsProof.Test262.AtomicSuspend.delivered
#print axioms JsProof.Test262.AtomicSuspend.progress
#print axioms JsProof.Test262.AtomicSuspend.Body
#print axioms JsProof.Test262.AtomicSuspend.Program
#print axioms JsProof.Test262.AtomicSuspend.runner
#print axioms JsProof.Test262.AtomicSuspend.checkPlan
#print axioms JsProof.Test262.AtomicSuspend.run
#print axioms JsProof.Test262.AtomicSuspend.Runs
#print axioms JsProof.Test262.AtomicSuspend.run_iff
#print axioms JsProof.Test262.AtomicSuspend.Runs.boundary
#print axioms JsProof.Test262.AtomicSuspend.Runs.transfer
#print axioms JsProof.Test262.AtomicSuspend.Runs.cleanup
#print axioms JsProof.Test262.AtomicSuspend.lex
#print axioms JsProof.Test262.AtomicSuspend.atom
#print axioms JsProof.Test262.AtomicSuspend.arg
#print axioms JsProof.Test262.AtomicSuspend.binding
#print axioms JsProof.Test262.AtomicSuspend.declarations
#print axioms JsProof.Test262.AtomicSuspend.call
#print axioms JsProof.Test262.AtomicSuspend.direct
#print axioms JsProof.Test262.AtomicSuspend.directList
#print axioms JsProof.Test262.AtomicSuspend.readDirect
#print axioms JsProof.Test262.AtomicSuspend.assign
#print axioms JsProof.Test262.AtomicSuspend.send
#print axioms JsProof.Test262.AtomicSuspend.sequence
#print axioms JsProof.Test262.AtomicSuspend.receive
#print axioms JsProof.Test262.AtomicSuspend.child
#print axioms JsProof.Test262.AtomicSuspend.child_read
#print axioms JsProof.Test262.AtomicSuspend.startup
#print axioms JsProof.Test262.AtomicSuspend.continuation
#print axioms JsProof.Test262.AtomicSuspend.linked
#print axioms JsProof.Test262.AtomicSuspend.readWorker
#print axioms JsProof.Test262.AtomicSuspend.readProgram
#print axioms JsProof.Test262.AtomicSuspend.parse
#print axioms JsProof.Test262.AtomicSuspend.consumed
#print axioms JsProof.Test262.AtomicSuspend.Spawned
#print axioms JsProof.Test262.AtomicSuspend.generated
#print axioms JsProof.Test262.AtomicSuspend.succeeds
#print axioms JsProof.Test262.AtomicSuspend.check
#print axioms JsProof.Test262.AtomicSuspend.Effects
#print axioms JsProof.Test262.AtomicSuspend.succeeds_iff
#print axioms JsProof.Test262.AtomicSuspend.check_iff
#print axioms JsProof.Test262.AtomicSuspend.Difference
#print axioms JsProof.Test262.AtomicSuspend.different
#print axioms JsProof.Test262.AtomicSuspend.Diagnostic2023
#print axioms JsProof.Test262.AtomicSuspend.pass_both
#print axioms JsProof.Test262.AtomicSuspend.Diagnostic2023.replay
#print axioms JsProof.Test262.AtomicSuspend.Diagnostic2023.direct
#print axioms JsProof.Test262.AtomicSuspend.Diagnostic2023.worker
