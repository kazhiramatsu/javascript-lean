import Test262ClassicForEmpty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForEmpty.Tests

def accepted (kind : Context) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read kind ts with
    | some task => check task
    | none => false
  | .error _ => false



def inner (site : String) :=
  "for(" ++ site ++ "count=0;;){if(count===supreme)break;else count++;}"

def reported (code wanted : String) :=
  "var supreme=3;var __evaluated=eval(\"" ++ code ++ "\");" ++
  "assert.sameValue(__evaluated," ++ wanted ++ ",'prior: '+__evaluated);"

example : accepted .nested (reported (inner "var ") "void 0") = true := by kernel_rfl
example : accepted .nested (reported (inner "var ") "2") = false := by kernel_rfl

example : accepted .direct ("var supreme=0;" ++ inner "var ") = true := by kernel_rfl
example : accepted .direct ("var supreme=9\nvar count;" ++ inner "") = true := by kernel_rfl
example : accepted .direct ("var supreme=9 var count;" ++ inner "") = false := by kernel_rfl
example : accepted .direct ("var supreme=9;" ++ inner "") = false := by kernel_rfl
example : accepted .direct (reported (inner "var ") "void 0") = false := by kernel_rfl
example : accepted .nested ("var supreme=9;" ++ inner "var ") = false := by kernel_rfl
example : accepted .nested (reported (inner "") "void 0") = false := by kernel_rfl
example : accepted .nested (reported (inner "var " ++ ";count=20") "void 0") = false := by kernel_rfl
example : accepted .nested (reported "for(var count=0;;){if(count===supreme)break;else count\n++;}" "void 0") =
    false := by kernel_rfl
example : accepted .nested (reported (inner "var ") "void 0" ++ "var extra;") = false := by kernel_rfl
example : (projection .nested true ⟨true,7,.undef⟩ 7).global = .missing := by rfl
example : (projection .nested false ⟨true,7,.undef⟩ 7).global = .own true (.num 7) := by rfl
example : (projection .nested true ⟨false,7,.undef⟩ 7).global = .own false (.num 7) := by rfl
example : ClassicFor.run (loop .edition16 2) [] 2 17 = none := by kernel_rfl
example : ClassicFor.run (loop .edition16 2) [] 3 17 = some (last .edition16 2) := by kernel_rfl
example : (last .es5 2).exit.finish = .normal (some (.num 1)) := by rfl
example : (last .edition16 2).exit.finish = .normal (some .undef) := by rfl


end JsProof.Test262.ClassicForEmpty.Tests

#print axioms JsProof.Test262.ClassicForEmpty.Rules
#print axioms JsProof.Test262.ClassicForEmpty.previous
#print axioms JsProof.Test262.ClassicForEmpty.selected
#print axioms JsProof.Test262.ClassicForEmpty.body
#print axioms JsProof.Test262.ClassicForEmpty.loop
#print axioms JsProof.Test262.ClassicForEmpty.returned
#print axioms JsProof.Test262.ClassicForEmpty.last
#print axioms JsProof.Test262.ClassicForEmpty.remaining
#print axioms JsProof.Test262.ClassicForEmpty.count_up
#print axioms JsProof.Test262.ClassicForEmpty.execution
#print axioms JsProof.Test262.ClassicForEmpty.finish
#print axioms JsProof.Test262.ClassicForEmpty.change_of_rules
#print axioms JsProof.Test262.ClassicForEmpty.increment_exact
#print axioms JsProof.Test262.ClassicForEmpty.Context
#print axioms JsProof.Test262.ClassicForEmpty.Site
#print axioms JsProof.Test262.ClassicForEmpty.Store
#print axioms JsProof.Test262.ClassicForEmpty.evalVar
#print axioms JsProof.Test262.ClassicForEmpty.Site.holding
#print axioms JsProof.Test262.ClassicForEmpty.Store.read
#print axioms JsProof.Test262.ClassicForEmpty.Store.put
#print axioms JsProof.Test262.ClassicForEmpty.resolve
#print axioms JsProof.Test262.ClassicForEmpty.eval_existing
#print axioms JsProof.Test262.ClassicForEmpty.Program
#print axioms JsProof.Test262.ClassicForEmpty.location
#print axioms JsProof.Test262.ClassicForEmpty.caller
#print axioms JsProof.Test262.ClassicForEmpty.visible
#print axioms JsProof.Test262.ClassicForEmpty.projection
#print axioms JsProof.Test262.ClassicForEmpty.CounterView
#print axioms JsProof.Test262.ClassicForEmpty.counters
#print axioms JsProof.Test262.ClassicForEmpty.lex
#print axioms JsProof.Test262.ClassicForEmpty.endInit
#print axioms JsProof.Test262.ClassicForEmpty.setLimit
#print axioms JsProof.Test262.ClassicForEmpty.clauses
#print axioms JsProof.Test262.ClassicForEmpty.direct
#print axioms JsProof.Test262.ClassicForEmpty.separate
#print axioms JsProof.Test262.ClassicForEmpty.expected
#print axioms JsProof.Test262.ClassicForEmpty.capsule
#print axioms JsProof.Test262.ClassicForEmpty.nested
#print axioms JsProof.Test262.ClassicForEmpty.read
#print axioms JsProof.Test262.ClassicForEmpty.Decoded
#print axioms JsProof.Test262.ClassicForEmpty.decoded
#print axioms JsProof.Test262.ClassicForEmpty.check
#print axioms JsProof.Test262.ClassicForEmpty.Observed
#print axioms JsProof.Test262.ClassicForEmpty.check_iff
#print axioms JsProof.Test262.ClassicForEmpty.Observed.completes
#print axioms JsProof.Test262.ClassicForEmpty.Pass
#print axioms JsProof.Test262.ClassicForEmpty.pass_both
#print axioms JsProof.Test262.ClassicForEmpty.replay
#print axioms JsProof.Test262.ClassicForEmpty.eval_result
