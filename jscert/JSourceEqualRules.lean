import JTIntro
import JCounterExamples
import JInitialProof

/-! The unmodified JSPretty rules overlap even at the entry of abstract
equality. JsPrettyRules.v:1396–1413 omits the type disequality test in
the second branch. JsInterpreter.v:1559–1566 performs that test. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed

def sourceNull : E .t_value := F.value_prim_1 F.prim_null_0

def sourceEquality (s : E .t_state) (c : E .t_execution_ctx) (b : E .t_bool) :=
  Judgment.expr s c (F.spec_equal_2 sourceNull sourceNull) (F.out_ter_2 s b)

theorem sourceNullValue : sourceNull.val = nullV := by
  change op {} "value_prim" [nullV] = nullV
  simp only [op,nullV,T.ok,List.all_cons,List.all_nil]
  rfl

theorem sourceNullType : F.type_null_0 = F.type_of_1 sourceNull := by
  apply Subtype.ext
  change _ = op {} "type_of" [sourceNull.val]
  rw [sourceNullValue]
  simp only [op,nullV,T.ok,List.all_cons,List.all_nil]
  rfl

theorem sourceNullSame : F.true_0 =
    F.equality_test_for_same_type_3 F.type_null_0 sourceNull sourceNull := by
  apply Subtype.ext
  change _ = op {} "equality_test_for_same_type" [atom "type_null",sourceNull.val,sourceNull.val]
  rw [sourceNullValue]
  simp only [op,atom,nullV,T.ok,List.all_cons,List.all_nil]
  rfl

theorem equalNullTrue (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx) :
    Typed.Derives cfg (sourceEquality s c F.true_0) := by
  apply Typed.Derives.red_spec_equal s c _ _ F.type_null_0 F.type_null_0 _ sourceNullType sourceNullType
  exact Typed.Derives.red_spec_equal_1_same_type s c _ _ _ _ sourceNullSame

theorem equalNullFalse (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx) :
    Typed.Derives cfg (sourceEquality s c F.false_0) := by
  apply Typed.Derives.red_spec_equal s c _ _ F.type_null_0 F.type_null_0 _ sourceNullType sourceNullType
  refine Typed.Derives.red_spec_equal_1_diff_type s c _ _ _ _ (F.spec_equal_2_1 F.false_0) _ ?_
    (Typed.Derives.red_spec_equal_2_return s c _)
  have u : F.type_null_0 ≠ F.type_undef_0 := by
    intro h
    have := congrArg (fun t => t.val.tag) h
    change "type_null" = "type_undef" at this
    contradiction
  have n : F.type_null_0 ≠ F.type_number_0 := by
    intro h
    have := congrArg (fun t => t.val.tag) h
    change "type_null" = "type_number" at this
    contradiction
  have t : F.type_null_0 ≠ F.type_string_0 := by
    intro h
    have := congrArg (fun t => t.val.tag) h
    change "type_null" = "type_string" at this
    contradiction
  have b : F.type_null_0 ≠ F.type_bool_0 := by
    intro h
    have := congrArg (fun t => t.val.tag) h
    change "type_null" = "type_bool" at this
    contradiction
  simp only [choose,u,n,t,b,and_false,false_and,or_false,ite_false]

theorem distinctAnswers (s : E .t_state) (safe : s.val.ok = true) :
    F.out_ter_2 s F.true_0 ≠ F.out_ter_2 s F.false_0 := by
  exact fun eq => ReferenceCases.distinct s safe (congrArg Subtype.val eq)

theorem nullOverlap (cfg : Input) (c : E .t_execution_ctx) :
    Typed.Derives cfg (sourceEquality F.state_initial_0 c F.true_0) ∧
    Typed.Derives cfg (sourceEquality F.state_initial_0 c F.false_0) ∧
    F.out_ter_2 F.state_initial_0 F.true_0 ≠ F.out_ter_2 F.state_initial_0 F.false_0 :=
  ⟨equalNullTrue ..,equalNullFalse ..,distinctAnswers _ Total.initial_ok⟩

/-- The repaired same-type branch still returns true on this input.
The execution rule for different types has an extra premise. -/
theorem executingNull (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx) :
    Execution.Derives cfg (sourceEquality s c F.true_0) := by
  apply Execution.Derives.red_spec_equal s c _ _ F.type_null_0 F.type_null_0 _
    sourceNullType sourceNullType
  exact Execution.Derives.red_spec_equal_1_same_type s c _ _ _ _ sourceNullSame

theorem noDifferentType (a b : E .t_type) (ha : a = F.type_of_1 sourceNull)
    (hb : b = F.type_of_1 sourceNull) : ¬ a ≠ b := fun h => h (ha.trans hb.symm)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.sourceNullValue
#print axioms JsProof.JSCert.Source.sourceNullType
#print axioms JsProof.JSCert.Source.sourceNullSame
#print axioms JsProof.JSCert.Source.equalNullTrue
#print axioms JsProof.JSCert.Source.equalNullFalse
#print axioms JsProof.JSCert.Source.distinctAnswers
#print axioms JsProof.JSCert.Source.nullOverlap
#print axioms JsProof.JSCert.Source.executingNull
#print axioms JsProof.JSCert.Source.noDifferentType
