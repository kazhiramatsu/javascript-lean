import Test262AtomicWindow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicWindow.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p



open AtomicViews (Generator)

def generators := "(view)=>0/-1,(view)=>'-0',(view)=>view.length - 1,(view)=>({toString:()=>'0',valueOf:false}),(view)=>({valueOf:()=>0})"
def agent := "$262.agent."
def report := agent ++ "report("
def next := agent ++ "getReport()"
def exampleText :=
  agent ++ "start(`var sab=new SharedArrayBuffer(1024);var ab=new ArrayBuffer(16);var good_indices=[" ++
  generators ++ "]; var view=new Int32Array(sab,32,20);view[0]=0; " ++
  report ++ "'one' + Atomics.wait(view,0,0,0)) // boundary\n" ++
  report ++ "'two' + Atomics.wait(view,0,37,0)); " ++
  "for(let IdxGen of good_indices){let Idx=IdxGen(view);view.fill(0); Atomics.store(view,Idx,37);" ++
  report ++ "'more' + Atomics.wait(view,Idx,0));}" ++ report ++ "'end');" ++ agent ++ "leaving();`);" ++
  "assert.sameValue(" ++ next ++ ",'onetimed-out','');" ++
  "assert.sameValue(" ++ next ++ ",'twonot-equal','');" ++
  "var r;while((r=" ++ next ++ ")!=='end'){assert.sameValue(r,'morenot-equal','');}"

def count (raw : String) : Option Nat := do
  let .ok ts := lex raw | none
  run false (← parse ts)

def rejected (oldText newText : String) :=
  let raw := exampleText.replace oldText newText
  raw != exampleText && !test raw

#guard count exampleText == some 7
#guard test exampleText true
#guard count (exampleText.replace generators "(view)=>'-0'") == some 3
#guard test (exampleText.replace " // boundary\n" ";")
#guard rejected " // boundary\n" " "
#guard rejected " // boundary\n" " /*comment*/ "
#guard rejected "=>0/-1" "=>0/1"
#guard rejected "=>'-0'" "=>'0'"
#guard rejected "(view)=>view.length" "(view)\n=>view.length"
#guard rejected "toString:()=>" "toString:()\n=>"
#guard rejected "valueOf:false" "valueOf:true"
#guard rejected "view.length - 1" "view.length"
#guard rejected "sab,32,20" "sab,36,20"
#guard rejected "sab,32,20" "ab,32,20"
#guard rejected "view[0]=0" "view[0]=37"
#guard rejected "view.fill(0)" "view.fill(1)"
#guard rejected "store(view,Idx,37)" "store(view,0,37)"
#guard rejected "view,Idx,0)" "view,Idx,0,33)"
#guard rejected "view,0,0,0" "view,0,0"
#guard rejected "onetimed-out" "oneok"
#guard rejected "twonot-equal" "twotimed-out"
#guard rejected "morenot-equal" "moreok"
#guard rejected "!=='end'" "!=='morenot-equal'"
#guard rejected "!=='end'" "!=='other'"
#guard rejected "leaving();" "leaving();x();"
#guard rejected "var ab" "var sab"
#guard rejected "IdxGen(view)" "IdxGen(ab)"
#guard rejected "one' +" "one${RUNNING}' +"
#guard rejected generators ""
#guard !test (exampleText ++ "extra();")

def probe : Program := ⟨⟨[.last],[],[],[],[1]⟩,[],[],[2],[1]⟩
example : drain probe [[2],[2],[1]] = some 2 := by kernel_rfl
example : drain probe [[2],[1],[1]] = none := by kernel_rfl
example : drain probe [[2]] = none := by kernel_rfl
example : (address .last).offset = 108 := by kernel_rfl
example : (address .minusText).offset = (address .negativeZero).offset := by kernel_rfl
example : advance [] (.object .callSecond) =
    [.exotic,.valueOf,.toString,AtomicViews.call,.exotic,.valueOf,.toString,AtomicViews.call] := by kernel_rfl
example (little : Bool) (h : Objects.DataViews.Bytes) :
    cell little 19 (update little .last h) = 37 :=
  (iteration little .last h []).seen


end JsProof.Test262.AtomicWindow.Tests

#print axioms JsProof.Test262.AtomicWindow.Events
#print axioms JsProof.Test262.AtomicWindow.trace
#print axioms JsProof.Test262.AtomicWindow.convert
#print axioms JsProof.Test262.AtomicWindow.dispatched
#print axioms JsProof.Test262.AtomicWindow.request
#print axioms JsProof.Test262.AtomicWindow.access
#print axioms JsProof.Test262.AtomicWindow.address
#print axioms JsProof.Test262.AtomicWindow.reaches
#print axioms JsProof.Test262.AtomicWindow.Twice
#print axioms JsProof.Test262.AtomicWindow.both_accesses
#print axioms JsProof.Test262.AtomicWindow.signed_zero
#print axioms JsProof.Test262.AtomicWindow.fmt
#print axioms JsProof.Test262.AtomicWindow.lane
#print axioms JsProof.Test262.AtomicWindow.clear
#print axioms JsProof.Test262.AtomicWindow.writes
#print axioms JsProof.Test262.AtomicWindow.clears
#print axioms JsProof.Test262.AtomicWindow.distinct
#print axioms JsProof.Test262.AtomicWindow.clear_frame
#print axioms JsProof.Test262.AtomicWindow.clear_known
#print axioms JsProof.Test262.AtomicWindow.contains
#print axioms JsProof.Test262.AtomicWindow.contains_mem
#print axioms JsProof.Test262.AtomicWindow.covers
#print axioms JsProof.Test262.AtomicWindow.covered
#print axioms JsProof.Test262.AtomicWindow.clear_seen
#print axioms JsProof.Test262.AtomicWindow.reset
#print axioms JsProof.Test262.AtomicWindow.put
#print axioms JsProof.Test262.AtomicWindow.probe
#print axioms JsProof.Test262.AtomicWindow.initial
#print axioms JsProof.Test262.AtomicWindow.opening
#print axioms JsProof.Test262.AtomicWindow.start
#print axioms JsProof.Test262.AtomicWindow.update
#print axioms JsProof.Test262.AtomicWindow.pair
#print axioms JsProof.Test262.AtomicWindow.stored
#print axioms JsProof.Test262.AtomicWindow.changed_only
#print axioms JsProof.Test262.AtomicWindow.events
#print axioms JsProof.Test262.AtomicWindow.cell
#print axioms JsProof.Test262.AtomicWindow.Opened
#print axioms JsProof.Test262.AtomicWindow.opened
#print axioms JsProof.Test262.AtomicWindow.Iteration
#print axioms JsProof.Test262.AtomicWindow.iteration
#print axioms JsProof.Test262.AtomicWindow.advance
#print axioms JsProof.Test262.AtomicWindow.visit
#print axioms JsProof.Test262.AtomicWindow.Loop
#print axioms JsProof.Test262.AtomicWindow.loop
#print axioms JsProof.Test262.AtomicWindow.Loop.determined
#print axioms JsProof.Test262.AtomicWindow.Loop.outside
#print axioms JsProof.Test262.AtomicWindow.Worker
#print axioms JsProof.Test262.AtomicWindow.Program
#print axioms JsProof.Test262.AtomicWindow.Worker.remaining
#print axioms JsProof.Test262.AtomicWindow.Worker.reports
#print axioms JsProof.Test262.AtomicWindow.startMail
#print axioms JsProof.Test262.AtomicWindow.accounted
#print axioms JsProof.Test262.AtomicWindow.delivered
#print axioms JsProof.Test262.AtomicWindow.continuable
#print axioms JsProof.Test262.AtomicWindow.same
#print axioms JsProof.Test262.AtomicWindow.drain
#print axioms JsProof.Test262.AtomicWindow.Drained
#print axioms JsProof.Test262.AtomicWindow.drain_iff
#print axioms JsProof.Test262.AtomicWindow.Drained.size
#print axioms JsProof.Test262.AtomicWindow.Checked
#print axioms JsProof.Test262.AtomicWindow.consume
#print axioms JsProof.Test262.AtomicWindow.consume_iff
#print axioms JsProof.Test262.AtomicWindow.run
#print axioms JsProof.Test262.AtomicWindow.Produced
#print axioms JsProof.Test262.AtomicWindow.produced
#print axioms JsProof.Test262.AtomicWindow.Produced.unique
#print axioms JsProof.Test262.AtomicWindow.Difference
#print axioms JsProof.Test262.AtomicWindow.Runs
#print axioms JsProof.Test262.AtomicWindow.distinct_results
#print axioms JsProof.Test262.AtomicWindow.run_iff
#print axioms JsProof.Test262.AtomicWindow.lex
#print axioms JsProof.Test262.AtomicWindow.part
#print axioms JsProof.Test262.AtomicWindow.scanWorker
#print axioms JsProof.Test262.AtomicWindow.worker_scanned
#print axioms JsProof.Test262.AtomicWindow.arrow
#print axioms JsProof.Test262.AtomicWindow.generator
#print axioms JsProof.Test262.AtomicWindow.generators
#print axioms JsProof.Test262.AtomicWindow.globals
#print axioms JsProof.Test262.AtomicWindow.report
#print axioms JsProof.Test262.AtomicWindow.separator
#print axioms JsProof.Test262.AtomicWindow.forOf
#print axioms JsProof.Test262.AtomicWindow.readWorker
#print axioms JsProof.Test262.AtomicWindow.child
#print axioms JsProof.Test262.AtomicWindow.parent
#print axioms JsProof.Test262.AtomicWindow.parent_worker
#print axioms JsProof.Test262.AtomicWindow.parse
#print axioms JsProof.Test262.AtomicWindow.consumed
#print axioms JsProof.Test262.AtomicWindow.succeeds
#print axioms JsProof.Test262.AtomicWindow.check
#print axioms JsProof.Test262.AtomicWindow.Effects
#print axioms JsProof.Test262.AtomicWindow.succeeds_iff
#print axioms JsProof.Test262.AtomicWindow.check_iff
#print axioms JsProof.Test262.AtomicWindow.Diagnostic2023
#print axioms JsProof.Test262.AtomicWindow.pass_both
#print axioms JsProof.Test262.AtomicWindow.pass_sloppy
#print axioms JsProof.Test262.AtomicWindow.pass_strict
#print axioms JsProof.Test262.AtomicWindow.replay
#print axioms JsProof.Test262.AtomicWindow.Diagnostic2023.outcomes
#print axioms JsProof.Test262.AtomicWindow.Diagnostic2023.witness
