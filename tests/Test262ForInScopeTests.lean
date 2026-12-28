import Test262ForInScope
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInScope.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false

def localCase (ret wanted : String) :=
  "let x=9;var probeDecl,probeBody;" ++
  "for(let[x,_=probeDecl=function(){return" ++ ret ++ "x;}] in {i:0})" ++
  "probeBody=function(){return x;};" ++
  "assert.sameValue(probeDecl(),'i','reference from ForDeclaration');" ++
  "assert.sameValue(probeBody(),'i','reference from statement body');" ++
  "assert.sameValue(x," ++ wanted ++ ");"

example : accepted .both (localCase " " "9") = true := by kernel_rfl
example : accepted .both (localCase " " "0") = false := by kernel_rfl
example : accepted .both (localCase "\n" "9") = false := by kernel_rfl
example : accepted .both (localCase " " "9" ++ "let z;") = false := by kernel_rfl
example : accepted .eval (localCase " " "9") = false := by kernel_rfl

def evalCase (source : String) :=
  "var probeBefore=function(){return x;};var x=0;var probeDecl,probeExpr,probeBody;" ++
  "for(let [_=probeDecl=function(){return x;}] in {'':(eval('" ++ source ++
  "'),probeExpr=function(){return x;})})probeBody=function(){return x;};" ++
  "assert.sameValue(probeBefore(),2,'reference preceding statement');" ++
  "assert.sameValue(probeDecl(),2,'reference from ForDeclaration');" ++
  "assert.sameValue(probeExpr(),2,'reference from AssignmentExpression');" ++
  "assert.sameValue(probeBody(),2,'reference from statement body');" ++
  "assert.sameValue(x,2,'reference following statement');"

example : accepted .eval (evalCase "var x = 2;") = true := by kernel_rfl
example : accepted .both (evalCase "var x = 2;") = false := by kernel_rfl
example : accepted .eval (evalCase "var x = 9;") = false := by kernel_rfl
example : accepted .eval (evalCase "var x = 2; x++;") = false := by kernel_rfl
example : accepted .both "assert.throws(ReferenceError,function(){let x=0;for(let x in {x}){}});" =
    true := by kernel_rfl
example : accepted .both "assert.throws(ReferenceError,function(){let x=0;for(let x in {}){}});" =
    false := by kernel_rfl
example : accepted .both "assert.throws(ReferenceError,function(){let x=0;for(var x in {x}){}});" =
    false := by kernel_rfl
example : pairs (ForOf.Lexical.num 9) = some ⟨true,true,true,2,3⟩ := by kernel_rfl
example : members = some memberResults := by kernel_rfl
example : characters [] = [] := by kernel_rfl
example : characters [55357,56832] = [text [55357,56832]] := by kernel_rfl

end JsProof.Test262.ForInScope.Tests

#print axioms JsProof.Test262.ForInScope.Form
#print axioms JsProof.Test262.ForInScope.text
#print axioms JsProof.Test262.ForInScope.characters
#print axioms JsProof.Test262.ForInScope.project
#print axioms JsProof.Test262.ForInScope.single
#print axioms JsProof.Test262.ForInScope.enumerate
#print axioms JsProof.Test262.ForInScope.singleton
#print axioms JsProof.Test262.ForInScope.sole
#print axioms JsProof.Test262.ForInScope.base
#print axioms JsProof.Test262.ForInScope.source
#print axioms JsProof.Test262.ForInScope.visit
#print axioms JsProof.Test262.ForInScope.run
#print axioms JsProof.Test262.ForInScope.ran
#print axioms JsProof.Test262.ForInScope.shared_run
#print axioms JsProof.Test262.ForInScope.local_run
#print axioms JsProof.Test262.ForInScope.retained
#print axioms JsProof.Test262.ForInScope.expression_tdz
#print axioms JsProof.Test262.ForInScope.empty_body
#print axioms JsProof.Test262.ForInScope.updated
#print axioms JsProof.Test262.ForInScope.carried
#print axioms JsProof.Test262.ForInScope.projection
#print axioms JsProof.Test262.ForInScope.receiver
#print axioms JsProof.Test262.ForInScope.three
#print axioms JsProof.Test262.ForInScope.associate
#print axioms JsProof.Test262.ForInScope.fill
#print axioms JsProof.Test262.ForInScope.separated
#print axioms JsProof.Test262.ForInScope.lookup
#print axioms JsProof.Test262.ForInScope.call
#print axioms JsProof.Test262.ForInScope.members
#print axioms JsProof.Test262.ForInScope.memberResults
#print axioms JsProof.Test262.ForInScope.original_keys
#print axioms JsProof.Test262.ForInScope.functions
#print axioms JsProof.Test262.ForInScope.two
#print axioms JsProof.Test262.ForInScope.alternatives
#print axioms JsProof.Test262.ForInScope.Checks
#print axioms JsProof.Test262.ForInScope.testPair
#print axioms JsProof.Test262.ForInScope.pairs
#print axioms JsProof.Test262.ForInScope.first_then_second
#print axioms JsProof.Test262.ForInScope.tdz
#print axioms JsProof.Test262.ForInScope.before_object
#print axioms JsProof.Test262.ForInScope.spelling
#print axioms JsProof.Test262.ForInScope.appendDigit
#print axioms JsProof.Test262.ForInScope.values
#print axioms JsProof.Test262.ForInScope.stringLoop
#print axioms JsProof.Test262.ForInScope.retained_digits
#print axioms JsProof.Test262.ForInScope.digits
#print axioms JsProof.Test262.ForInScope.digit_answer
#print axioms JsProof.Test262.ForInScope.Mode
#print axioms JsProof.Test262.ForInScope.Action
#print axioms JsProof.Test262.ForInScope.observe
#print axioms JsProof.Test262.ForInScope.Program
#print axioms JsProof.Test262.ForInScope.check
#print axioms JsProof.Test262.ForInScope.Observed
#print axioms JsProof.Test262.ForInScope.check_iff
#print axioms JsProof.Test262.ForInScope.piece
#print axioms JsProof.Test262.ForInScope.scan
#print axioms JsProof.Test262.ForInScope.lex
#print axioms JsProof.Test262.ForInScope.no_assign
#print axioms JsProof.Test262.ForInScope.readTdz
#print axioms JsProof.Test262.ForInScope.readDigits
#print axioms JsProof.Test262.ForInScope.memberCheck
#print axioms JsProof.Test262.ForInScope.readMembers
#print axioms JsProof.Test262.ForInScope.disjunction
#print axioms JsProof.Test262.ForInScope.readBoundary
#print axioms JsProof.Test262.ForInScope.readLocal
#print axioms JsProof.Test262.ForInScope.bare
#print axioms JsProof.Test262.ForInScope.sharedChecks
#print axioms JsProof.Test262.ForInScope.head
#print axioms JsProof.Test262.ForInScope.variables
#print axioms JsProof.Test262.ForInScope.bodyVar
#print axioms JsProof.Test262.ForInScope.evalVar
#print axioms JsProof.Test262.ForInScope.read
#print axioms JsProof.Test262.ForInScope.allowed
#print axioms JsProof.Test262.ForInScope.Pass
#print axioms JsProof.Test262.ForInScope.pass_both
#print axioms JsProof.Test262.ForInScope.pass_sloppy
#print axioms JsProof.Test262.ForInScope.replay
#print axioms JsProof.Test262.ForInScope.no_strict_eval
