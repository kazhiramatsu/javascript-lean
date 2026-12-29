import Test262AtomicBatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicBatch.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def loop := "for(var i=0;i<NUMAGENT;i++){"
def array (name ctor width : String) :=
  "const " ++ name ++ "=new " ++ ctor ++ "(new SharedArrayBuffer(" ++ ctor ++
    ".BYTES_PER_ELEMENT*" ++ width ++ "));"
def start (decl name ctor one body : String) :=
  "$262.agent.start(`$262.agent.receiveBroadcast(function(sab){" ++ decl ++ " " ++ name ++
    "=new " ++ ctor ++ "(sab); Atomics.add(" ++ name ++ ",${RUNNING}," ++ one ++ ");" ++
    body ++ "$262.agent.leaving();});`);"
def call (name goal args count : String) :=
  "$262.agent.safeBroadcast(" ++ name ++ ");$262.agent.waitUntil(" ++ name ++
    ",RUNNING," ++ goal ++ ");$262.agent.tryYield(); assert.sameValue(Atomics.notify(" ++
    name ++ "," ++ args ++ ")," ++ count ++ ",'count');"
def report (i s : String) :=
  "assert.sameValue(reports[" ++ i ++ "],'" ++ s ++ " ok','item');"
def firstTwo :=
  "const reports=[];" ++ loop ++
    "reports.push($262.agent.getReport());}reports.sort();" ++ report "0" "A" ++ report "1" "B"
def labels (arg := "") :=
  "const RUNNING=0;const WAIT_INDEX=1;const BUFFER_SIZE=2;const NUMAGENT=4;" ++
    loop ++ start "const" "i32a" "Int32Array" "1"
    ("var status=Atomics.wait(i32a,${WAIT_INDEX},0);var name=String.fromCharCode(0x41+${i});" ++
    "$262.agent.report(name+' '+status);") ++ "}" ++ array "i32a" "Int32Array" "BUFFER_SIZE" ++
    call "i32a" "NUMAGENT" ("WAIT_INDEX" ++ arg) "NUMAGENT" ++ firstTwo ++
    report "2" "C" ++ report "3" "D"
def group :=
  "const WAIT_INDEX=0;const RUNNING=1;const NUMAGENT=3;const BUFFER_SIZE=4;" ++
    loop ++ start "const" "i32a" "Int32Array" "1"
    "$262.agent.report('A '+Atomics.wait(i32a,${WAIT_INDEX},0));" ++ "}" ++
    array "i32a" "Int32Array" "BUFFER_SIZE" ++ call "i32a" "NUMAGENT" "WAIT_INDEX" "NUMAGENT" ++
    loop ++ "assert.sameValue($262.agent.getReport(),'A ok','text');}"
def mixed :=
  "const WAIT_INDEX=0;const RUNNING=1;const NUMAGENT=2;const NOTIFYCOUNT=2;" ++
    start "var" "i32a" "Int32Array" "1" "$262.agent.report('A '+Atomics.wait(i32a,0,0,undefined));" ++
    start "var" "i32a" "Int32Array" "1" "$262.agent.report('B '+Atomics.wait(i32a,0,0));" ++
    array "i32a" "Int32Array" "4" ++ call "i32a" "NUMAGENT" "WAIT_INDEX,NOTIFYCOUNT" "NOTIFYCOUNT" ++
    firstTwo
def nan (big : Bool) :=
  let name := if big then "i64a" else "i32a"
  let ctor := if big then "BigInt64Array" else "Int32Array"
  let one := if big then "1n" else "1"
  let zero := if big then "0n" else "0"
  let arr := array name ctor "4"
  (if big then arr else "") ++ "const RUNNING=1;" ++ start "const" name ctor one
    ("$262.agent.report(Atomics.wait(" ++ name ++ ",0," ++ zero ++ ",NaN));") ++
    (if big then "" else arr) ++ call name one "0" "1" ++
    "assert.sameValue($262.agent.getReport(),'ok','text');"

#guard test (labels "")
#guard test (labels ",undefined") true
#guard test group
#guard test mixed true
#guard test (nan true)
#guard test (nan false) true
#guard !test (labels ",0")
#guard !test ((labels "").replace "NUMAGENT=4" "NUMAGENT=3")
#guard !test ((labels "").replace "i++" "i\n++")
#guard !test ((labels "").replace "0x41" "0x41n")
#guard !test ((labels "").replace "${i}" "0")
#guard !test ((labels "").replace "${WAIT_INDEX}" "${RUNNING}")
#guard !test ((labels "").replace "${RUNNING}" "${MISSING}")
#guard !test ((labels "").replace "D ok" "A ok")
#guard !test ((labels "").replace "reports.sort();" "")
#guard !test ((labels "").replace (report "3" "D") "")
#guard !test (group.replace "NUMAGENT=3" "NUMAGENT=4")
#guard !test (group.replace "A ok" "A timed-out")
#guard !test (group.replace "$262.agent.leaving();" "")
#guard !test (group.replace "tryYield();" "tryYield();$262.agent.tryYield();")
#guard !test (mixed.replace "NOTIFYCOUNT=2" "NOTIFYCOUNT=1")
#guard !test (mixed.replace "0,undefined" "0,1")
#guard !test (mixed.replace "B " "A ")
#guard !test (mixed.replace "var i32a" "const i32a")
#guard !test ((nan true).replace "1n" "1")
#guard !test ((nan true).replace "0n" "0")
#guard !test ((nan false).replace "NaN" "0")
#guard !test ((nan false).replace "),1,'count'" "),0,'count'")
#guard !test ((nan false) ++ "unexpected();")

example : (ring .mixed [1] AtomicRetry.fresh).1 = 1 := by kernel_rfl
example : outcome .mixed [0] [1] [0] =
    ⟨.wrongCount 1 2,1,[],[GeneratorMeta.ascii "A ok"]⟩ := by kernel_rfl
example : outcome (.labels true) [1,3,0,2] [] [2,0,3,1] =
    ⟨.returned,5,["C ok","A ok","D ok","B ok"].map GeneratorMeta.ascii,[]⟩ := by kernel_rfl
example : run false ⟨.nan true,0,[GeneratorMeta.ascii "ok"]⟩ = none := by kernel_rfl
example : run true ⟨.common,3,expected .common⟩ = some 4 := by kernel_rfl
example : run false ⟨.mixed,2,expected .mixed⟩ = some 3 := by kernel_rfl


end JsProof.Test262.AtomicBatch.Tests

#print axioms JsProof.Test262.AtomicBatch.Earlier
#print axioms JsProof.Test262.AtomicBatch.textual_injective
#print axioms JsProof.Test262.AtomicBatch.Earlier.antisymm
#print axioms JsProof.Test262.AtomicBatch.entry_source
#print axioms JsProof.Test262.AtomicBatch.key_order
#print axioms JsProof.Test262.AtomicBatch.ordered_output
#print axioms JsProof.Test262.AtomicBatch.unique
#print axioms JsProof.Test262.AtomicBatch.mapped
#print axioms JsProof.Test262.AtomicBatch.decorated_text
#print axioms JsProof.Test262.AtomicBatch.reordered
#print axioms JsProof.Test262.AtomicBatch.Kind
#print axioms JsProof.Test262.AtomicBatch.Kind.agents
#print axioms JsProof.Test262.AtomicBatch.Kind.view
#print axioms JsProof.Test262.AtomicBatch.Kind.running
#print axioms JsProof.Test262.AtomicBatch.Kind.location
#print axioms JsProof.Test262.AtomicBatch.Kind.key
#print axioms JsProof.Test262.AtomicBatch.Kind.count
#print axioms JsProof.Test262.AtomicBatch.Kind.notice
#print axioms JsProof.Test262.AtomicBatch.Kind.timeout
#print axioms JsProof.Test262.AtomicBatch.Kind.sorts
#print axioms JsProof.Test262.AtomicBatch.Kind.span
#print axioms JsProof.Test262.AtomicBatch.bounded
#print axioms JsProof.Test262.AtomicBatch.present
#print axioms JsProof.Test262.AtomicBatch.charCode
#print axioms JsProof.Test262.AtomicBatch.label
#print axioms JsProof.Test262.AtomicBatch.message
#print axioms JsProof.Test262.AtomicBatch.expected
#print axioms JsProof.Test262.AtomicBatch.held
#print axioms JsProof.Test262.AtomicBatch.called
#print axioms JsProof.Test262.AtomicBatch.park
#print axioms JsProof.Test262.AtomicBatch.register
#print axioms JsProof.Test262.AtomicBatch.registered
#print axioms JsProof.Test262.AtomicBatch.Schedule
#print axioms JsProof.Test262.AtomicBatch.Schedule.amount
#print axioms JsProof.Test262.AtomicBatch.Schedule.full_iff
#print axioms JsProof.Test262.AtomicBatch.capacity
#print axioms JsProof.Test262.AtomicBatch.dispatch
#print axioms JsProof.Test262.AtomicBatch.ring
#print axioms JsProof.Test262.AtomicBatch.selected
#print axioms JsProof.Test262.AtomicBatch.remain
#print axioms JsProof.Test262.AtomicBatch.remaining
#print axioms JsProof.Test262.AtomicBatch.addresses
#print axioms JsProof.Test262.AtomicBatch.returns
#print axioms JsProof.Test262.AtomicBatch.physical
#print axioms JsProof.Test262.AtomicBatch.ready
#print axioms JsProof.Test262.AtomicBatch.possible
#print axioms JsProof.Test262.AtomicBatch.writes
#print axioms JsProof.Test262.AtomicBatch.Pushed
#print axioms JsProof.Test262.AtomicBatch.pushes
#print axioms JsProof.Test262.AtomicBatch.default_sort
#print axioms JsProof.Test262.AtomicBatch.sameText
#print axioms JsProof.Test262.AtomicBatch.constant
#print axioms JsProof.Test262.AtomicBatch.Seen
#print axioms JsProof.Test262.AtomicBatch.seen
#print axioms JsProof.Test262.AtomicBatch.boxed_injective
#print axioms JsProof.Test262.AtomicBatch.seen_iff
#print axioms JsProof.Test262.AtomicBatch.Program
#print axioms JsProof.Test262.AtomicBatch.Verdict
#print axioms JsProof.Test262.AtomicBatch.Observation
#print axioms JsProof.Test262.AtomicBatch.arrived
#print axioms JsProof.Test262.AtomicBatch.outcome
#print axioms JsProof.Test262.AtomicBatch.Observed
#print axioms JsProof.Test262.AtomicBatch.classify
#print axioms JsProof.Test262.AtomicBatch.run
#print axioms JsProof.Test262.AtomicBatch.Runs
#print axioms JsProof.Test262.AtomicBatch.run_iff
#print axioms JsProof.Test262.AtomicBatch.returned
#print axioms JsProof.Test262.AtomicBatch.Runs.result
#print axioms JsProof.Test262.AtomicBatch.Witness
#print axioms JsProof.Test262.AtomicBatch.Runs.witness
#print axioms JsProof.Test262.AtomicBatch.Runs.yes
#print axioms JsProof.Test262.AtomicBatch.Runs.no
#print axioms JsProof.Test262.AtomicBatch.Runs.partial
#print axioms JsProof.Test262.AtomicBatch.Part
#print axioms JsProof.Test262.AtomicBatch.Pattern
#print axioms JsProof.Test262.AtomicBatch.field
#print axioms JsProof.Test262.AtomicBatch.codeAt
#print axioms JsProof.Test262.AtomicBatch.Parsed
#print axioms JsProof.Test262.AtomicBatch.parsed
#print axioms JsProof.Test262.AtomicBatch.decimal
#print axioms JsProof.Test262.AtomicBatch.checkDigits
#print axioms JsProof.Test262.AtomicBatch.checkedDigit
#print axioms JsProof.Test262.AtomicBatch.decimal_ok
#print axioms JsProof.Test262.AtomicBatch.part
#print axioms JsProof.Test262.AtomicBatch.fill
#print axioms JsProof.Test262.AtomicBatch.Rendered
#print axioms JsProof.Test262.AtomicBatch.rendered
#print axioms JsProof.Test262.AtomicBatch.Expanded
#print axioms JsProof.Test262.AtomicBatch.expanded
#print axioms JsProof.Test262.AtomicBatch.token
#print axioms JsProof.Test262.AtomicBatch.scan
#print axioms JsProof.Test262.AtomicBatch.Scanned
#print axioms JsProof.Test262.AtomicBatch.scanned
#print axioms JsProof.Test262.AtomicBatch.delay
#print axioms JsProof.Test262.AtomicBatch.wait
#print axioms JsProof.Test262.AtomicBatch.statements
#print axioms JsProof.Test262.AtomicBatch.worker
#print axioms JsProof.Test262.AtomicBatch.accepted
#print axioms JsProof.Test262.AtomicBatch.Generated
#print axioms JsProof.Test262.AtomicBatch.generated
#print axioms JsProof.Test262.AtomicBatch.lex
#print axioms JsProof.Test262.AtomicBatch.hasUndefined
#print axioms JsProof.Test262.AtomicBatch.identify
#print axioms JsProof.Test262.AtomicBatch.bindNat
#print axioms JsProof.Test262.AtomicBatch.loop
#print axioms JsProof.Test262.AtomicBatch.setup
#print axioms JsProof.Test262.AtomicBatch.Scripts
#print axioms JsProof.Test262.AtomicBatch.Scripts.child
#print axioms JsProof.Test262.AtomicBatch.start
#print axioms JsProof.Test262.AtomicBatch.Started
#print axioms JsProof.Test262.AtomicBatch.started
#print axioms JsProof.Test262.AtomicBatch.more
#print axioms JsProof.Test262.AtomicBatch.More
#print axioms JsProof.Test262.AtomicBatch.added
#print axioms JsProof.Test262.AtomicBatch.scripts
#print axioms JsProof.Test262.AtomicBatch.Children
#print axioms JsProof.Test262.AtomicBatch.children
#print axioms JsProof.Test262.AtomicBatch.allocation
#print axioms JsProof.Test262.AtomicBatch.broadcast
#print axioms JsProof.Test262.AtomicBatch.indexToken
#print axioms JsProof.Test262.AtomicBatch.countTokens
#print axioms JsProof.Test262.AtomicBatch.claim
#print axioms JsProof.Test262.AtomicBatch.direct
#print axioms JsProof.Test262.AtomicBatch.elements
#print axioms JsProof.Test262.AtomicBatch.checks
#print axioms JsProof.Test262.AtomicBatch.parse
#print axioms JsProof.Test262.AtomicBatch.Spawned
#print axioms JsProof.Test262.AtomicBatch.consumed
#print axioms JsProof.Test262.AtomicBatch.succeeds
#print axioms JsProof.Test262.AtomicBatch.check
#print axioms JsProof.Test262.AtomicBatch.Effects
#print axioms JsProof.Test262.AtomicBatch.succeeds_iff
#print axioms JsProof.Test262.AtomicBatch.check_iff
#print axioms JsProof.Test262.AtomicBatch.Pass
#print axioms JsProof.Test262.AtomicBatch.pass_both
#print axioms JsProof.Test262.AtomicBatch.pass_sloppy
#print axioms JsProof.Test262.AtomicBatch.pass_strict
#print axioms JsProof.Test262.AtomicBatch.replay
#print axioms JsProof.Test262.AtomicBatch.Pass.alternatives
