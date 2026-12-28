import Test262ThrowArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ThrowArray.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def fixture (expr start stop access : String) :=
  "var mycars=new Array();mycars[0]='a';mycars[1]='b';mycars[2]='c';" ++
  "var mycars2=new Array();mycars2[0]='x';mycars2[1]='y';mycars2[2]='z';" ++
  "try{throw " ++ expr ++ ";}catch(e){for(var i=" ++ start ++ ";i<" ++ stop ++
  ";i++){if(e[i]!==" ++ access ++ ") throw new Test262Error('1'+i+'2'+i+'3'+i+'4'+i+'5'+e[i]);}}"

theorem combined : accepted (fixture "mycars.concat(new Array('x','y','z'))"
    "3" "6" "mycars2[i-3]") = true := by kernel_rfl

theorem stale : accepted (fixture "mycars" "0" "3" "mycars2[i]") = false := by kernel_rfl

theorem identity : accepted (fixture "mycars" "0" "3" "mycars[i]") = true := by kernel_rfl
theorem overrun : accepted (fixture "mycars" "3" "4" "mycars[i]") = false := by kernel_rfl
theorem empty : accepted (fixture "mycars" "2" "2" "mycars[i]") = false := by kernel_rfl
theorem negative : accepted (fixture "mycars" "0" "1" "mycars[i-1]") = false := by kernel_rfl
theorem otherCall : accepted (fixture "mycars.slice()" "0" "3" "mycars[i]") = false := by kernel_rfl
theorem lineTerminator : accepted (fixture "\nmycars" "0" "3" "mycars[i]") = false :=
  by kernel_rfl
theorem trailing : accepted (fixture "mycars" "0" "3" "mycars[i]" ++ "i=0;") = false :=
  by kernel_rfl

end JsProof.Test262.ThrowArray.Tests

#print axioms JsProof.Test262.ThrowArray.Triple
#print axioms JsProof.Test262.ThrowArray.str
#print axioms JsProof.Test262.ThrowArray.Triple.args
#print axioms JsProof.Test262.ThrowArray.allocate
#print axioms JsProof.Test262.ThrowArray.make
#print axioms JsProof.Test262.ThrowArray.Made
#print axioms JsProof.Test262.ThrowArray.make_iff
#print axioms JsProof.Test262.ThrowArray.Made.fresh
#print axioms JsProof.Test262.ThrowArray.setup
#print axioms JsProof.Test262.ThrowArray.Built
#print axioms JsProof.Test262.ThrowArray.setup_iff
#print axioms JsProof.Test262.ThrowArray.Names
#print axioms JsProof.Test262.ThrowArray.Arg
#print axioms JsProof.Test262.ThrowArray.Names.index
#print axioms JsProof.Test262.ThrowArray.Arg.eval
#print axioms JsProof.Test262.ThrowArray.Arg.Ready
#print axioms JsProof.Test262.ThrowArray.arg_iff
#print axioms JsProof.Test262.ThrowArray.Expression
#print axioms JsProof.Test262.ThrowArray.lookup
#print axioms JsProof.Test262.ThrowArray.lookup_iff
#print axioms JsProof.Test262.ThrowArray.combine
#print axioms JsProof.Test262.ThrowArray.Combined
#print axioms JsProof.Test262.ThrowArray.combine_iff
#print axioms JsProof.Test262.ThrowArray.Evaluated
#print axioms JsProof.Test262.ThrowArray.eval
#print axioms JsProof.Test262.ThrowArray.eval_iff
#print axioms JsProof.Test262.ThrowArray.Evaluated.method
#print axioms JsProof.Test262.ThrowArray.State
#print axioms JsProof.Test262.ThrowArray.Window
#print axioms JsProof.Test262.ThrowArray.Window.good
#print axioms JsProof.Test262.ThrowArray.load
#print axioms JsProof.Test262.ThrowArray.load_iff
#print axioms JsProof.Test262.ThrowArray.compareAt
#print axioms JsProof.Test262.ThrowArray.EqualAt
#print axioms JsProof.Test262.ThrowArray.compare_iff
#print axioms JsProof.Test262.ThrowArray.EqualAt.paired
#print axioms JsProof.Test262.ThrowArray.Scan
#print axioms JsProof.Test262.ThrowArray.walk
#print axioms JsProof.Test262.ThrowArray.walk_iff
#print axioms JsProof.Test262.ThrowArray.Scan.counts
#print axioms JsProof.Test262.ThrowArray.Scan.each
#print axioms JsProof.Test262.ThrowArray.Window.run
#print axioms JsProof.Test262.ThrowArray.Window.Read
#print axioms JsProof.Test262.ThrowArray.window_iff
#print axioms JsProof.Test262.ThrowArray.Window.Read.post
#print axioms JsProof.Test262.ThrowArray.Window.Read.observed
#print axioms JsProof.Test262.ThrowArray.Windows
#print axioms JsProof.Test262.ThrowArray.ranges
#print axioms JsProof.Test262.ThrowArray.ranges_iff
#print axioms JsProof.Test262.ThrowArray.width
#print axioms JsProof.Test262.ThrowArray.Windows.exact
#print axioms JsProof.Test262.ThrowArray.Windows.progress
#print axioms JsProof.Test262.ThrowArray.Trial
#print axioms JsProof.Test262.ThrowArray.Trial.body
#print axioms JsProof.Test262.ThrowArray.Trial.handler
#print axioms JsProof.Test262.ThrowArray.Trial.run
#print axioms JsProof.Test262.ThrowArray.Trial.Proved
#print axioms JsProof.Test262.ThrowArray.trial_iff
#print axioms JsProof.Test262.ThrowArray.Trial.Proved.execution
#print axioms JsProof.Test262.ThrowArray.trials
#print axioms JsProof.Test262.ThrowArray.Executed
#print axioms JsProof.Test262.ThrowArray.trials_iff
#print axioms JsProof.Test262.ThrowArray.comparisons
#print axioms JsProof.Test262.ThrowArray.Executed.count
#print axioms JsProof.Test262.ThrowArray.Executed.progress
#print axioms JsProof.Test262.ThrowArray.Program
#print axioms JsProof.Test262.ThrowArray.run
#print axioms JsProof.Test262.ThrowArray.check
#print axioms JsProof.Test262.ThrowArray.Observed
#print axioms JsProof.Test262.ThrowArray.check_iff
#print axioms JsProof.Test262.ThrowArray.lex
#print axioms JsProof.Test262.ThrowArray.Reader
#print axioms JsProof.Test262.ThrowArray.item
#print axioms JsProof.Test262.ThrowArray.declared
#print axioms JsProof.Test262.ThrowArray.named
#print axioms JsProof.Test262.ThrowArray.operand
#print axioms JsProof.Test262.ThrowArray.expression
#print axioms JsProof.Test262.ThrowArray.message
#print axioms JsProof.Test262.ThrowArray.window
#print axioms JsProof.Test262.ThrowArray.moreWindows
#print axioms JsProof.Test262.ThrowArray.trial
#print axioms JsProof.Test262.ThrowArray.moreTrials
#print axioms JsProof.Test262.ThrowArray.parse
#print axioms JsProof.Test262.ThrowArray.Pass
#print axioms JsProof.Test262.ThrowArray.pass_both
#print axioms JsProof.Test262.ThrowArray.replay
#print axioms JsProof.Test262.ThrowArray.Tests.combined
#print axioms JsProof.Test262.ThrowArray.Tests.stale
#print axioms JsProof.Test262.ThrowArray.Tests.identity
#print axioms JsProof.Test262.ThrowArray.Tests.overrun
#print axioms JsProof.Test262.ThrowArray.Tests.empty
#print axioms JsProof.Test262.ThrowArray.Tests.negative
#print axioms JsProof.Test262.ThrowArray.Tests.otherCall
#print axioms JsProof.Test262.ThrowArray.Tests.lineTerminator
#print axioms JsProof.Test262.ThrowArray.Tests.trailing
