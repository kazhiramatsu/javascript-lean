import Test262AsyncAtomicNotify
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicNotify.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"

def setup (big := false) (ctor := "SharedArrayBuffer") :=
  let view := if big then "BigInt64Array" else "Int32Array"
  lead ++ "const " ++ (if big then "i64a" else "i32a") ++ " = new " ++ view ++
    "(new " ++ ctor ++ "(" ++ view ++ ".BYTES_PER_ELEMENT * 4));"



def directStart (args : String) (newline := "") :=
  "let {async,value}=Atomics.waitAsync(i32a,0," ++ args ++
  ");value.then(result" ++ newline ++ "=>{"

def same (out := "ok") :=
  "assert.sameValue(result,'" ++ out ++ "','The value of `result` is \"ok\"');"

def finish := ".then($DONE,$DONE);"
def directEnd (pair := finish) := "},$DONE)" ++ pair
def notify (view := "i32a") := "Atomics.notify(" ++ view ++ ",0);"
def directBody (args : String) (out := "ok") :=
  directStart args ++ same out ++ directEnd ++ notify
def direct (args : String) (out := "ok") := setup false ++ directBody args out

def hooks := "const valueOf={valueOf(){return undefined;}};" ++
  "const toPrimitive={[Symbol.toPrimitive](){return undefined;}};"

def item (suffix : String) := "Atomics.waitAsync(i64a,0,0n" ++ suffix ++ ").value"

def claimAt (i : String) :=
  let arg := "outcomes[" ++ i ++ "]"
  "assert.sameValue(" ++ arg ++ ",'ok','The value of " ++ arg ++ " is \"ok\"');"

def many (args body : String) (decl := hooks) :=
  setup true ++ decl ++ "Promise.all([" ++ args ++ "]).then(outcomes=>{" ++ body ++ "})" ++
    finish ++ notify "i64a"

def inputs := item "" ++ "," ++ item ",undefined" ++ "," ++ item ",valueOf" ++
  "," ++ item ",toPrimitive"

example : test (direct "0") = true := by kernel_rfl
example : test (direct "0,undefined") true = true := by kernel_rfl
example : test (many inputs (claimAt "0" ++ claimAt "1" ++ claimAt "2" ++ claimAt "3"))
    = true := by kernel_rfl
example : test (many (item "" ++ ",") (claimAt "0")) true = true := by kernel_rfl
example : test (many (item "") (claimAt "1")) = false := by kernel_rfl
example : test (many (item ",valueOf") (claimAt "0") "") = false := by kernel_rfl
example : test (many (item ",valueOf") (claimAt "0")
  "const valueOf={valueOf(){return 0;}};") = false := by kernel_rfl
example : test (many (item ",valueOf") (claimAt "0")
  "const valueOf={valueOf(){return\nundefined;}};") = false := by kernel_rfl
example : test (many (item "" ++ ",,") (claimAt "0")) = false := by kernel_rfl
example : test (many (item "") "") = false := by kernel_rfl
example : test (direct "1") = false := by kernel_rfl
example : test (direct "0,0") = false := by kernel_rfl
example : test (direct "0" "not-equal") = false := by kernel_rfl
example : test (direct "0" ++ "$DONE();") = false := by kernel_rfl
example : test (setup false "ArrayBuffer" ++ directBody "0") = false := by kernel_rfl
example : test (setup false ++ directStart "0" "\n" ++ same ++ directEnd ++ notify)
    = false := by kernel_rfl
example : test (setup false ++ directStart "0" ++ same ++ directEnd)
    = false := by kernel_rfl
example : test (setup false ++ directStart "0" ++ same ++ directEnd ++ notify "i64a")
    = false := by kernel_rfl
example : test (setup false ++ directStart "0" ++ same ++ directEnd ".then($DONE);" ++ notify)
    = false := by kernel_rfl


end JsProof.Test262.AsyncAtomicNotify.Tests

#print axioms JsProof.Test262.AsyncAtomicNotify.notifiedText
#print axioms JsProof.Test262.AsyncAtomicNotify.notifiedValue
#print axioms JsProof.Test262.AsyncAtomicNotify.fulfilled
#print axioms JsProof.Test262.AsyncAtomicNotify.answers
#print axioms JsProof.Test262.AsyncAtomicNotify.length_answers
#print axioms JsProof.Test262.AsyncAtomicNotify.Phase
#print axioms JsProof.Test262.AsyncAtomicNotify.promise
#print axioms JsProof.Test262.AsyncAtomicNotify.Slice
#print axioms JsProof.Test262.AsyncAtomicNotify.Slice.frame
#print axioms JsProof.Test262.AsyncAtomicNotify.Slice.ignored
#print axioms JsProof.Test262.AsyncAtomicNotify.create
#print axioms JsProof.Test262.AsyncAtomicNotify.create_fresh
#print axioms JsProof.Test262.AsyncAtomicNotify.create_keeps
#print axioms JsProof.Test262.AsyncAtomicNotify.create_slice
#print axioms JsProof.Test262.AsyncAtomicNotify.subscribe
#print axioms JsProof.Test262.AsyncAtomicNotify.Frame
#print axioms JsProof.Test262.AsyncAtomicNotify.subscribed
#print axioms JsProof.Test262.AsyncAtomicNotify.WaitState
#print axioms JsProof.Test262.AsyncAtomicNotify.sleeper
#print axioms JsProof.Test262.AsyncAtomicNotify.requests
#print axioms JsProof.Test262.AsyncAtomicNotify.signals
#print axioms JsProof.Test262.AsyncAtomicNotify.add
#print axioms JsProof.Test262.AsyncAtomicNotify.addAll
#print axioms JsProof.Test262.AsyncAtomicNotify.arrived
#print axioms JsProof.Test262.AsyncAtomicNotify.request_count
#print axioms JsProof.Test262.AsyncAtomicNotify.dispatch
#print axioms JsProof.Test262.AsyncAtomicNotify.wake
#print axioms JsProof.Test262.AsyncAtomicNotify.Woken
#print axioms JsProof.Test262.AsyncAtomicNotify.notify_all
#print axioms JsProof.Test262.AsyncAtomicNotify.Woken.repeated
#print axioms JsProof.Test262.AsyncAtomicNotify.deliver
#print axioms JsProof.Test262.AsyncAtomicNotify.resolve_all
#print axioms JsProof.Test262.AsyncAtomicNotify.duplicate_ignored
#print axioms JsProof.Test262.AsyncAtomicNotify.configure
#print axioms JsProof.Test262.AsyncAtomicNotify.configured
#print axioms JsProof.Test262.AsyncAtomicNotify.Armed
#print axioms JsProof.Test262.AsyncAtomicNotify.attach
#print axioms JsProof.Test262.AsyncAtomicNotify.armed
#print axioms JsProof.Test262.AsyncAtomicNotify.Armed.notified
#print axioms JsProof.Test262.AsyncAtomicNotify.discharge
#print axioms JsProof.Test262.AsyncAtomicNotify.collected
#print axioms JsProof.Test262.AsyncAtomicNotify.Many
#print axioms JsProof.Test262.AsyncAtomicNotify.many_total
#print axioms JsProof.Test262.AsyncAtomicNotify.Many.unique
#print axioms JsProof.Test262.AsyncAtomicNotify.direct
#print axioms JsProof.Test262.AsyncAtomicNotify.Single
#print axioms JsProof.Test262.AsyncAtomicNotify.single_total
#print axioms JsProof.Test262.AsyncAtomicNotify.Single.unique
#print axioms JsProof.Test262.AsyncAtomicNotify.Single.once_iff
#print axioms JsProof.Test262.AsyncAtomicNotify.accepted
#print axioms JsProof.Test262.AsyncAtomicNotify.Waits
#print axioms JsProof.Test262.AsyncAtomicNotify.waits_iff
#print axioms JsProof.Test262.AsyncAtomicNotify.Waits.pending
#print axioms JsProof.Test262.AsyncAtomicNotify.notify_gate
#print axioms JsProof.Test262.AsyncAtomicNotify.Waits.validated
#print axioms JsProof.Test262.AsyncAtomicNotify.observations
#print axioms JsProof.Test262.AsyncAtomicNotify.observed
#print axioms JsProof.Test262.AsyncAtomicNotify.Prototypes
#print axioms JsProof.Test262.AsyncAtomicNotify.Exposed
#print axioms JsProof.Test262.AsyncAtomicNotify.shell
#print axioms JsProof.Test262.AsyncAtomicNotify.filled
#print axioms JsProof.Test262.AsyncAtomicNotify.descriptors
#print axioms JsProof.Test262.AsyncAtomicNotify.allocate
#print axioms JsProof.Test262.AsyncAtomicNotify.Present
#print axioms JsProof.Test262.AsyncAtomicNotify.allocated
#print axioms JsProof.Test262.AsyncAtomicNotify.Present.reads
#print axioms JsProof.Test262.AsyncAtomicNotify.issue
#print axioms JsProof.Test262.AsyncAtomicNotify.Exposed.waiter
#print axioms JsProof.Test262.AsyncAtomicNotify.Issued
#print axioms JsProof.Test262.AsyncAtomicNotify.issued
#print axioms JsProof.Test262.AsyncAtomicNotify.Route
#print axioms JsProof.Test262.AsyncAtomicNotify.Route.start
#print axioms JsProof.Test262.AsyncAtomicNotify.Route.Allows
#print axioms JsProof.Test262.AsyncAtomicNotify.Route.allows
#print axioms JsProof.Test262.AsyncAtomicNotify.allowed_iff
#print axioms JsProof.Test262.AsyncAtomicNotify.Route.Finished
#print axioms JsProof.Test262.AsyncAtomicNotify.Route.total
#print axioms JsProof.Test262.AsyncAtomicNotify.Route.once
#print axioms JsProof.Test262.AsyncAtomicNotify.Program
#print axioms JsProof.Test262.AsyncAtomicNotify.Program.enabled
#print axioms JsProof.Test262.AsyncAtomicNotify.run
#print axioms JsProof.Test262.AsyncAtomicNotify.Runs
#print axioms JsProof.Test262.AsyncAtomicNotify.run_iff
#print axioms JsProof.Test262.AsyncAtomicNotify.Runs.effects
#print axioms JsProof.Test262.AsyncAtomicNotify.lex
#print axioms JsProof.Test262.AsyncAtomicNotify.elements
#print axioms JsProof.Test262.AsyncAtomicNotify.claim
#print axioms JsProof.Test262.AsyncAtomicNotify.claims
#print axioms JsProof.Test262.AsyncAtomicNotify.readSubscriptions
#print axioms JsProof.Test262.AsyncAtomicNotify.readProgram
#print axioms JsProof.Test262.AsyncAtomicNotify.parse
#print axioms JsProof.Test262.AsyncAtomicNotify.consumed
#print axioms JsProof.Test262.AsyncAtomicNotify.succeeds
#print axioms JsProof.Test262.AsyncAtomicNotify.check
#print axioms JsProof.Test262.AsyncAtomicNotify.Effects
#print axioms JsProof.Test262.AsyncAtomicNotify.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicNotify.check_iff
#print axioms JsProof.Test262.AsyncAtomicNotify.Pass
#print axioms JsProof.Test262.AsyncAtomicNotify.pass_both
#print axioms JsProof.Test262.AsyncAtomicNotify.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicNotify.pass_strict
#print axioms JsProof.Test262.AsyncAtomicNotify.replay
#print axioms JsProof.Test262.AsyncAtomicNotify.Pass.observes
