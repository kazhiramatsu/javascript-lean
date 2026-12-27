import Test262ForOfScope
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Lexical.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match read mode ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false




def statementVar (order : String) :=
  "var probeBefore=function(){return x;};var " ++ order ++ ",probeBody;var x=3;" ++
  "for(let [_,__=probeDecl=function(){return x;}] of " ++
  "[[probeExpr=function(){return x;}]]) var x=7,___=probeBody=function(){return x;};" ++
  "assert.sameValue(probeBefore(),7,'reference preceding statement');" ++
  "assert.sameValue(probeExpr(),7,'reference from AssignmentExpression');" ++
  "assert.sameValue(probeDecl(),7,'reference from ForDelaration');" ++
  "assert.sameValue(probeBody(),7,'reference from statement body');" ++
  "assert.sameValue(x,7,'reference following statement');"

example : accepted .both (statementVar "probeExpr,probeDecl") = true := by kernel_rfl
example : accepted .both (statementVar "probeExpr,probeExpr") = false := by kernel_rfl

def firstLast (ret expected : String) :=
  "let x=5;var probeFirst,probeSecond;for(let x of [7,9])" ++
  "if(!probeFirst)probeFirst=function(){return" ++ ret ++ "x;};" ++
  "else probeSecond=function(){return x;};assert.sameValue(probeFirst()," ++
  expected ++ ");assert.sameValue(probeSecond(),9);"

example : accepted .both (firstLast " " "7") = true := by kernel_rfl
example : accepted .both (firstLast "\n" "7") = false := by kernel_rfl

example : accepted .both (firstLast " " "5") = false := by kernel_rfl
example : accepted .sloppy (firstLast " " "7") = false := by kernel_rfl
example : accepted .both (firstLast " " "7" ++ "x++;") = false := by kernel_rfl
example : accepted .sloppy "for(var x of []) let/*\n*/x=8;" = true := by kernel_rfl
example : accepted .sloppy "for(var x of []) let /**/ x=8;" = false := by kernel_rfl
example : accepted .both "for(var x of []) let\nx=8;" = false := by kernel_rfl
example : accepted .sloppy "for(var x of []) let\n{}" = true := by kernel_rfl
example : accepted .sloppy "for(var x of []) let {}" = false := by kernel_rfl
example : accepted .both "assert.throws(ReferenceError,function(){let x=8;for(let x of [x]){}});" =
    true := by kernel_rfl
example : accepted .both "assert.throws(ReferenceError,function(){let x=8;for(var x of [x]){}});" =
    false := by kernel_rfl

def scopedEval (code : String) :=
  "var probeBefore=function(){return x;};var x=8;var probeDecl,probeExpr,probeBody;" ++
  "for(let [_=probeDecl=function(){return x;}] of [[eval('" ++ code ++
  "'),probeExpr=function(){return x;}]])probeBody=function(){return x;};" ++
  "assert.sameValue(probeBefore(),2,'reference preceding statement');" ++
  "assert.sameValue(probeDecl(),2,'reference from ForDeclaration');" ++
  "assert.sameValue(probeExpr(),2,'reference from AssignmentExpression');" ++
  "assert.sameValue(probeBody(),2,'reference from statement body');" ++
  "assert.sameValue(x,2,'reference following statement');"
example : accepted .eval (scopedEval "var x = 2;") = true := by kernel_rfl
example : accepted .both (scopedEval "var x = 2;") = false := by kernel_rfl
example : accepted .sloppy (scopedEval "var x = 2;") = false := by kernel_rfl
example : accepted .eval (scopedEval "var x = 2; x;") = false := by kernel_rfl
example : accepted .eval (scopedEval "let x = 2;") = false := by kernel_rfl

example : (lexical (num 37) (num 5) .insideArray [⟨.expr,.referenceError⟩,
    ⟨.decl,.normal (num 5)⟩,⟨.body,.normal (num 5)⟩,⟨.before,.normal (num 37)⟩]).check =
    true := by kernel_rfl
example : (lexical (num 37) (num 5) .insideArray [⟨.expr,.normal (num 5)⟩]).check =
    false := by kernel_rfl
example : sumCalls false 2 1 3 =
    some [.normal (num 6),.normal (num 1),.normal (num 2),.normal (num 3)] := by kernel_rfl
example : sumCalls true 1 1 3 = none := by kernel_rfl

end JsProof.Test262.ForOf.Lexical.Tests

#print axioms JsProof.Test262.ForOf.Lexical.Atom
#print axioms JsProof.Test262.ForOf.Lexical.num
#print axioms JsProof.Test262.ForOf.Lexical.undefinedText
#print axioms JsProof.Test262.ForOf.Lexical.Slot
#print axioms JsProof.Test262.ForOf.Lexical.Address
#print axioms JsProof.Test262.ForOf.Lexical.Environment
#print axioms JsProof.Test262.ForOf.Lexical.extend
#print axioms JsProof.Test262.ForOf.Lexical.globals
#print axioms JsProof.Test262.ForOf.Lexical.temporary
#print axioms JsProof.Test262.ForOf.Lexical.Local
#print axioms JsProof.Test262.ForOf.Lexical.Memory
#print axioms JsProof.Test262.ForOf.Lexical.Memory.outerWrite
#print axioms JsProof.Test262.ForOf.Lexical.Memory.bind
#print axioms JsProof.Test262.ForOf.Lexical.Memory.fresh
#print axioms JsProof.Test262.ForOf.Lexical.findLocal
#print axioms JsProof.Test262.ForOf.Lexical.Memory.lookup
#print axioms JsProof.Test262.ForOf.Lexical.Answer
#print axioms JsProof.Test262.ForOf.Lexical.load
#print axioms JsProof.Test262.ForOf.Lexical.typeStatement
#print axioms JsProof.Test262.ForOf.Lexical.Body
#print axioms JsProof.Test262.ForOf.Lexical.Closure
#print axioms JsProof.Test262.ForOf.Lexical.Closure.invoke
#print axioms JsProof.Test262.ForOf.Lexical.missing_type
#print axioms JsProof.Test262.ForOf.Lexical.head_tdz
#print axioms JsProof.Test262.ForOf.Lexical.head_no_x
#print axioms JsProof.Test262.ForOf.Lexical.live_outer
#print axioms JsProof.Test262.ForOf.Lexical.localize
#print axioms JsProof.Test262.ForOf.Lexical.at_split
#print axioms JsProof.Test262.ForOf.Lexical.preserved
#print axioms JsProof.Test262.ForOf.Lexical.sees_own
#print axioms JsProof.Test262.ForOf.Lexical.collect
#print axioms JsProof.Test262.ForOf.Lexical.frames
#print axioms JsProof.Test262.ForOf.Lexical.invokeList
#print axioms JsProof.Test262.ForOf.Lexical.answers
#print axioms JsProof.Test262.ForOf.Lexical.captured
#print axioms JsProof.Test262.ForOf.Lexical.site
#print axioms JsProof.Test262.ForOf.Lexical.address_at
#print axioms JsProof.Test262.ForOf.Lexical.distinct
#print axioms JsProof.Test262.ForOf.Lexical.head_retained
#print axioms JsProof.Test262.ForOf.Lexical.Site
#print axioms JsProof.Test262.ForOf.Lexical.State
#print axioms JsProof.Test262.ForOf.Lexical.State.capture
#print axioms JsProof.Test262.ForOf.Lexical.State.call
#print axioms JsProof.Test262.ForOf.Lexical.State.setOuter
#print axioms JsProof.Test262.ForOf.Lexical.Probe
#print axioms JsProof.Test262.ForOf.Lexical.Probe.test
#print axioms JsProof.Test262.ForOf.Lexical.Expr
#print axioms JsProof.Test262.ForOf.Lexical.evaluate
#print axioms JsProof.Test262.ForOf.Lexical.row
#print axioms JsProof.Test262.ForOf.Lexical.atValue
#print axioms JsProof.Test262.ForOf.Lexical.Pattern
#print axioms JsProof.Test262.ForOf.Lexical.enter
#print axioms JsProof.Test262.ForOf.Lexical.initializePattern
#print axioms JsProof.Test262.ForOf.Lexical.Statement
#print axioms JsProof.Test262.ForOf.Lexical.statement
#print axioms JsProof.Test262.ForOf.Lexical.Timing
#print axioms JsProof.Test262.ForOf.Lexical.Experiment
#print axioms JsProof.Test262.ForOf.Lexical.prepare
#print axioms JsProof.Test262.ForOf.Lexical.perform
#print axioms JsProof.Test262.ForOf.Lexical.Experiment.check
#print axioms JsProof.Test262.ForOf.Lexical.experiment_iff
#print axioms JsProof.Test262.ForOf.Lexical.Place
#print axioms JsProof.Test262.ForOf.Lexical.lexical
#print axioms JsProof.Test262.ForOf.Lexical.early
#print axioms JsProof.Test262.ForOf.Lexical.shared
#print axioms JsProof.Test262.ForOf.Lexical.lexical_split
#print axioms JsProof.Test262.ForOf.Lexical.inside_tdz
#print axioms JsProof.Test262.ForOf.Lexical.empty_tdz
#print axioms JsProof.Test262.ForOf.Lexical.shared_var
#print axioms JsProof.Test262.ForOf.Lexical.eval_default
#print axioms JsProof.Test262.ForOf.Lexical.Table
#print axioms JsProof.Test262.ForOf.Lexical.assign
#print axioms JsProof.Test262.ForOf.Lexical.atIndex
#print axioms JsProof.Test262.ForOf.Lexical.callAt
#print axioms JsProof.Test262.ForOf.Lexical.assigned
#print axioms JsProof.Test262.ForOf.Lexical.Totals
#print axioms JsProof.Test262.ForOf.Lexical.sumStep
#print axioms JsProof.Test262.ForOf.Lexical.sumStep_exact
#print axioms JsProof.Test262.ForOf.Lexical.totals
#print axioms JsProof.Test262.ForOf.Lexical.readTotals
#print axioms JsProof.Test262.ForOf.Lexical.sumCalls
#print axioms JsProof.Test262.ForOf.Lexical.ordered_sum
#print axioms JsProof.Test262.ForOf.Lexical.bindNext
#print axioms JsProof.Test262.ForOf.Lexical.select
#print axioms JsProof.Test262.ForOf.Lexical.select_both
#print axioms JsProof.Test262.ForOf.Lexical.destructured
#print axioms JsProof.Test262.ForOf.Lexical.restored
#print axioms JsProof.Test262.ForOf.Lexical.readVar
#print axioms JsProof.Test262.ForOf.Lexical.repeated
#print axioms JsProof.Test262.ForOf.Lexical.redeclaration
#print axioms JsProof.Test262.ForOf.Lexical.Mode
#print axioms JsProof.Test262.ForOf.Lexical.Action
#print axioms JsProof.Test262.ForOf.Lexical.Action.observe
#print axioms JsProof.Test262.ForOf.Lexical.shadow_before_iteration
#print axioms JsProof.Test262.ForOf.Lexical.EmptyResult
#print axioms JsProof.Test262.ForOf.Lexical.emptyLoop
#print axioms JsProof.Test262.ForOf.Lexical.empty_no_read
#print axioms JsProof.Test262.ForOf.Lexical.separate_write
#print axioms JsProof.Test262.ForOf.Lexical.Program
#print axioms JsProof.Test262.ForOf.Lexical.check
#print axioms JsProof.Test262.ForOf.Lexical.Observed
#print axioms JsProof.Test262.ForOf.Lexical.check_iff
#print axioms JsProof.Test262.ForOf.Lexical.atom
#print axioms JsProof.Test262.ForOf.Lexical.declaration
#print axioms JsProof.Test262.ForOf.Lexical.assignAtom
#print axioms JsProof.Test262.ForOf.Lexical.closure
#print axioms JsProof.Test262.ForOf.Lexical.typeofClosure
#print axioms JsProof.Test262.ForOf.Lexical.sameValue
#print axioms JsProof.Test262.ForOf.Lexical.throws
#print axioms JsProof.Test262.ForOf.Lexical.readTdz
#print axioms JsProof.Test262.ForOf.Lexical.readPair
#print axioms JsProof.Test262.ForOf.Lexical.readBoundary
#print axioms JsProof.Test262.ForOf.Lexical.indexed
#print axioms JsProof.Test262.ForOf.Lexical.readSum
#print axioms JsProof.Test262.ForOf.Lexical.readPattern
#print axioms JsProof.Test262.ForOf.Lexical.counted
#print axioms JsProof.Test262.ForOf.Lexical.countedEnd
#print axioms JsProof.Test262.ForOf.Lexical.duplicate
#print axioms JsProof.Test262.ForOf.Lexical.simple
#print axioms JsProof.Test262.ForOf.Lexical.asi
#print axioms JsProof.Test262.ForOf.Lexical.named
#print axioms JsProof.Test262.ForOf.Lexical.subject
#print axioms JsProof.Test262.ForOf.Lexical.test
#print axioms JsProof.Test262.ForOf.Lexical.failed
#print axioms JsProof.Test262.ForOf.Lexical.capture
#print axioms JsProof.Test262.ForOf.Lexical.before
#print axioms JsProof.Test262.ForOf.Lexical.expression
#print axioms JsProof.Test262.ForOf.Lexical.defaultField
#print axioms JsProof.Test262.ForOf.Lexical.captureBody
#print axioms JsProof.Test262.ForOf.Lexical.emptyHead
#print axioms JsProof.Test262.ForOf.Lexical.bindings
#print axioms JsProof.Test262.ForOf.Lexical.input
#print axioms JsProof.Test262.ForOf.Lexical.lexicalChecks
#print axioms JsProof.Test262.ForOf.Lexical.iteration
#print axioms JsProof.Test262.ForOf.Lexical.declarations
#print axioms JsProof.Test262.ForOf.Lexical.sharedHead
#print axioms JsProof.Test262.ForOf.Lexical.sharedChecks
#print axioms JsProof.Test262.ForOf.Lexical.bodyVar
#print axioms JsProof.Test262.ForOf.Lexical.evalText
#print axioms JsProof.Test262.ForOf.Lexical.evalVar
#print axioms JsProof.Test262.ForOf.Lexical.read
#print axioms JsProof.Test262.ForOf.Lexical.eval_only
#print axioms JsProof.Test262.ForOf.Lexical.allowed
#print axioms JsProof.Test262.ForOf.Lexical.Pass
#print axioms JsProof.Test262.ForOf.Lexical.pass_both
#print axioms JsProof.Test262.ForOf.Lexical.pass_sloppy
#print axioms JsProof.Test262.ForOf.Lexical.replay
#print axioms JsProof.Test262.ForOf.Lexical.no_strict_eval
