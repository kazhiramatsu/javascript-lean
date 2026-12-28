import Test262TemplateCacheLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateCacheLoop.Tests


open GeneratorMeta (ascii)
def accepts (dynamic : Bool) (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse dynamic ts with
    | some p => check p
    | none => false
  | .error _ => false




def introLoop (name : String) :=
  "let " ++ name ++ "=[];function tag(templateObject){" ++ name ++ ".push(templateObject);}"

def outerLoop := introLoop "templates" ++
  "let a=1;for(let i=0;i<2;i++){tag`x${a}`;}"

def evalLoop := introLoop "objs" ++
  "for(let a=0;a<2;a++){eval(\"\\\n(function(){for(let b=0;b<2;b++){tag`${a}${b}`;}})();\\\n\");}"

theorem local_loop :
    accepts false (outerLoop ++ "assert.sameValue(templates[0],templates[1]);") =
      true := by kernel_rfl

theorem two_compilations :
    accepts true (evalLoop ++ "assert.notSameValue(objs[0],objs[2]);") =
      true := by kernel_rfl

theorem one_closure :
    accepts true (evalLoop ++ "assert.notSameValue(objs[2],objs[3]);") =
      false := by kernel_rfl

theorem forbidden_eval : accepts false (evalLoop ++ "assert.sameValue(objs.length,4);") =
    false := by kernel_rfl
theorem missing_push :
    accepts false (outerLoop ++ "assert.sameValue(templates.length,1);") = false := by kernel_rfl
theorem no_assertions : accepts false outerLoop = false := by kernel_rfl
theorem wrong_exit :
    accepts false (introLoop "templates" ++
      "let a=1;for(let i=0;i<3;i++){tag`${a}`;}assert.sameValue(templates.length,2);") =
    false := by kernel_rfl


end JsProof.Test262.TemplateCacheLoop.Tests

#print axioms JsProof.Test262.TemplateCacheLoop.readonly
#print axioms JsProof.Test262.TemplateCacheLoop.disjoint
#print axioms JsProof.Test262.TemplateCacheLoop.put_other
#print axioms JsProof.Test262.TemplateCacheLoop.length_other
#print axioms JsProof.Test262.TemplateCacheLoop.pushed
#print axioms JsProof.Test262.TemplateCacheLoop.push_advance
#print axioms JsProof.Test262.TemplateCacheLoop.twice
#print axioms JsProof.Test262.TemplateCacheLoop.Iterates
#print axioms JsProof.Test262.TemplateCacheLoop.bounds
#print axioms JsProof.Test262.TemplateCacheLoop.counted
#print axioms JsProof.Test262.TemplateCacheLoop.twice_iff
#print axioms JsProof.Test262.TemplateCacheLoop.two_runs
#print axioms JsProof.Test262.TemplateCacheLoop.complete
#print axioms JsProof.Test262.TemplateCacheLoop.tag
#print axioms JsProof.Test262.TemplateCacheLoop.emptyArray
#print axioms JsProof.Test262.TemplateCacheLoop.target
#print axioms JsProof.Test262.TemplateCacheLoop.initial
#print axioms JsProof.Test262.TemplateCacheLoop.ready
#print axioms JsProof.Test262.TemplateCacheLoop.env
#print axioms JsProof.Test262.TemplateCacheLoop.site
#print axioms JsProof.Test262.TemplateCacheLoop.Event
#print axioms JsProof.Test262.TemplateCacheLoop.Event.after
#print axioms JsProof.Test262.TemplateCacheLoop.visit
#print axioms JsProof.Test262.TemplateCacheLoop.Visited
#print axioms JsProof.Test262.TemplateCacheLoop.visit_iff
#print axioms JsProof.Test262.TemplateCacheLoop.Visited.advance
#print axioms JsProof.Test262.TemplateCacheLoop.Row
#print axioms JsProof.Test262.TemplateCacheLoop.row
#print axioms JsProof.Test262.TemplateCacheLoop.done
#print axioms JsProof.Test262.TemplateCacheLoop.Executed
#print axioms JsProof.Test262.TemplateCacheLoop.row_iff
#print axioms JsProof.Test262.TemplateCacheLoop.Executed.moves
#print axioms JsProof.Test262.TemplateCacheLoop.Executed.equal
#print axioms JsProof.Test262.TemplateCacheLoop.Read.opening
#print axioms JsProof.Test262.TemplateCacheLoop.Read.header
#print axioms JsProof.Test262.TemplateCacheLoop.Read.inner
#print axioms JsProof.Test262.TemplateCacheLoop.entered
#print axioms JsProof.Test262.TemplateCacheLoop.enters
#print axioms JsProof.Test262.TemplateCacheLoop.again
#print axioms JsProof.Test262.TemplateCacheLoop.outer
#print axioms JsProof.Test262.TemplateCacheLoop.Inner
#print axioms JsProof.Test262.TemplateCacheLoop.Ran
#print axioms JsProof.Test262.TemplateCacheLoop.inner_moves
#print axioms JsProof.Test262.TemplateCacheLoop.inner_iff
#print axioms JsProof.Test262.TemplateCacheLoop.outer_iff
#print axioms JsProof.Test262.TemplateCacheLoop.Ran.pattern
#print axioms JsProof.Test262.TemplateCacheLoop.engine
#print axioms JsProof.Test262.TemplateCacheLoop.performs
#print axioms JsProof.Test262.TemplateCacheLoop.blocked
#print axioms JsProof.Test262.TemplateCacheLoop.Ran.evals
#print axioms JsProof.Test262.TemplateCacheLoop.read
#print axioms JsProof.Test262.TemplateCacheLoop.ReadValue
#print axioms JsProof.Test262.TemplateCacheLoop.read_iff
#print axioms JsProof.Test262.TemplateCacheLoop.slots
#print axioms JsProof.Test262.TemplateCacheLoop.Holds
#print axioms JsProof.Test262.TemplateCacheLoop.slots_iff
#print axioms JsProof.Test262.TemplateCacheLoop.Probe
#print axioms JsProof.Test262.TemplateCacheLoop.test
#print axioms JsProof.Test262.TemplateCacheLoop.Observed
#print axioms JsProof.Test262.TemplateCacheLoop.test_iff
#print axioms JsProof.Test262.TemplateCacheLoop.each
#print axioms JsProof.Test262.TemplateCacheLoop.each_iff
#print axioms JsProof.Test262.TemplateCacheLoop.inspect
#print axioms JsProof.Test262.TemplateCacheLoop.Seen
#print axioms JsProof.Test262.TemplateCacheLoop.inspect_iff
#print axioms JsProof.Test262.TemplateCacheLoop.two
#print axioms JsProof.Test262.TemplateCacheLoop.four
#print axioms JsProof.Test262.TemplateCacheLoop.Program
#print axioms JsProof.Test262.TemplateCacheLoop.Program.eval
#print axioms JsProof.Test262.TemplateCacheLoop.lex
#print axioms JsProof.Test262.TemplateCacheLoop.Read.setup
#print axioms JsProof.Test262.TemplateCacheLoop.Read.index
#print axioms JsProof.Test262.TemplateCacheLoop.Read.probe
#print axioms JsProof.Test262.TemplateCacheLoop.Read.ordinary
#print axioms JsProof.Test262.TemplateCacheLoop.Read.dynamic
#print axioms JsProof.Test262.TemplateCacheLoop.Read.script
#print axioms JsProof.Test262.TemplateCacheLoop.parse
#print axioms JsProof.Test262.TemplateCacheLoop.parse_iff
#print axioms JsProof.Test262.TemplateCacheLoop.execute
#print axioms JsProof.Test262.TemplateCacheLoop.check
#print axioms JsProof.Test262.TemplateCacheLoop.Effects
#print axioms JsProof.Test262.TemplateCacheLoop.check_iff
#print axioms JsProof.Test262.TemplateCacheLoop.Pass
#print axioms JsProof.Test262.TemplateCacheLoop.pass_both
#print axioms JsProof.Test262.TemplateCacheLoop.replay
#print axioms JsProof.Test262.TemplateCacheLoop.Tests.local_loop
#print axioms JsProof.Test262.TemplateCacheLoop.Tests.two_compilations
#print axioms JsProof.Test262.TemplateCacheLoop.Tests.one_closure
#print axioms JsProof.Test262.TemplateCacheLoop.Tests.forbidden_eval
#print axioms JsProof.Test262.TemplateCacheLoop.Tests.missing_push
#print axioms JsProof.Test262.TemplateCacheLoop.Tests.no_assertions
#print axioms JsProof.Test262.TemplateCacheLoop.Tests.wrong_exit
