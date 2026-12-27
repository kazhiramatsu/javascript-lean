import Test262AssignmentProperty
import Test262Reflexivity

/-!
Small controls for effect order, identity, constructor and observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentProperty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
#print axioms JsProof.Objects.Assignment.Super.write_iff
#print axioms JsProof.Objects.Assignment.Super.resolved
#print axioms JsProof.Objects.Assignment.Super.success
#print axioms JsProof.Objects.Assignment.Super.index_throw
#print axioms JsProof.Objects.Assignment.Super.rhs_throw
#print axioms JsProof.Objects.Assignment.Super.null_after_rhs
#print axioms JsProof.Test262.AssignmentProperty.lexAll
#print axioms JsProof.Test262.AssignmentProperty.parse
#print axioms JsProof.Test262.AssignmentProperty.Program.both
#print axioms JsProof.Test262.AssignmentProperty.entered
#print axioms JsProof.Test262.AssignmentProperty.static_call
#print axioms JsProof.Test262.AssignmentProperty.exec_iff
#print axioms JsProof.Test262.AssignmentProperty.trial_iff
#print axioms JsProof.Test262.AssignmentProperty.index_before_rhs
#print axioms JsProof.Test262.AssignmentProperty.rhs_before_key
#print axioms JsProof.Test262.AssignmentProperty.empty_iff
#print axioms JsProof.Test262.AssignmentProperty.effect_preserved
#print axioms JsProof.Test262.AssignmentProperty.count_iff
#print axioms JsProof.Test262.AssignmentProperty.Count.Passed.nested
#print axioms JsProof.Test262.AssignmentProperty.first
#print axioms JsProof.Test262.AssignmentProperty.repeated
#print axioms JsProof.Test262.AssignmentProperty.no_second_result
#print axioms JsProof.Test262.AssignmentProperty.test_iff
#print axioms JsProof.Test262.AssignmentProperty.Probe.Observed.order
#print axioms JsProof.Test262.AssignmentProperty.run_iff
#print axioms JsProof.Test262.AssignmentProperty.check_iff
#print axioms JsProof.Test262.AssignmentProperty.Passed.unique
#print axioms JsProof.Test262.AssignmentProperty.pass
#print axioms JsProof.Test262.AssignmentProperty.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def member (base seen : String) :=
  "var count=2;var base=" ++ base ++
  ";assert.throws(TypeError,function(){base.prop=count+=5;});assert.sameValue(count," ++ seen ++ ");"

def staticSite (property seen : String) :=
  "var count=5;class C{static m(){super" ++ property ++
  "=count+=4;}}Object.setPrototypeOf(C,null);assert.throws(TypeError,function(){C.m();});" ++
  "assert.sameValue(count," ++ seen ++ ");"

theorem effect : accepted (member "undefined" "7") = true := by kernel_rfl
theorem stale : accepted (member "null" "2") = false := by kernel_rfl
theorem succeeds : accepted (member "{}" "7") = false := by kernel_rfl
theorem home : accepted (staticSite ".x" "9") = true := by kernel_rfl
theorem computed_home : accepted (staticSite "[2]" "9") = true := by kernel_rfl
theorem missing_update : accepted (staticSite "[2]" "5") = false := by kernel_rfl

def dummy := "function(){throw new DummyError();}"
def sentinel := "function(){throw new Test262Error('unexpected');}"
def throwing (derived call : Bool) (expected left right : String) :=
  "assert.throws(" ++ expected ++ ",function(){" ++
  (if derived then "" else "var base=undefined;") ++
  "var prop=" ++ (if call then left else "{toString:" ++ left ++ "}") ++
  ";var expr=" ++ right ++ ";" ++
  (if derived then "class C extends class{}{m(){super" else "base") ++
  (if call then "[prop()]" else "[prop]") ++ "=expr();" ++
  (if derived then "}}(new C()).m();" else "") ++ "});"
def pair (derived : Bool) (expected left right : String) :=
  "function DummyError(){}" ++ throwing derived true expected left right ++
    throwing derived false expected right left

theorem ordinary_key :
    accepted (pair false "DummyError" dummy sentinel) = true := by kernel_rfl
theorem super_key :
    accepted (pair true "DummyError" dummy sentinel) = true := by kernel_rfl
theorem wrong_ctor :
    accepted (pair false "TypeError" dummy sentinel) = false := by kernel_rfl
theorem wrong_stage :
    accepted (pair true "DummyError" sentinel dummy) = false := by kernel_rfl
theorem wrong_rhs :
    accepted ("function DummyError(){}" ++ throwing false true "DummyError" dummy sentinel ++
      throwing false false "DummyError" dummy sentinel) = false := by kernel_rfl
theorem throw_break :
    accepted (pair true "DummyError" "function(){throw\nnew DummyError();}" sentinel) = false := by
  kernel_rfl

def keyProbe (expr : String) :=
  "var propKeyEvaluated=false;var base={};var prop={toString:function(){" ++
  "assert(!propKeyEvaluated);propKeyEvaluated=true;return 'z';}};" ++
  "var expr=function(){return" ++ expr ++ ";};base[prop]=expr();"

theorem keyed : accepted (keyProbe " 8") = true := by kernel_rfl
theorem return_break : accepted (keyProbe "\n8") = false := by kernel_rfl
theorem trailing : accepted (keyProbe " 8" ++ "alert();") = false := by kernel_rfl
end JsProof.Test262.AssignmentProperty
