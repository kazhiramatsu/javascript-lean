import ValueBridgeRoundtrip

set_option backward.match.sparseCases false

namespace JsProof.Values.BridgeExamples

open Bridge

private def sample : Tree Atom :=
  .cond (.bin .orOp (.leaf .input) (.leaf (.lit (.flag false))))
    (.bin .andOp (.leaf (.lit (.flag true))) (.leaf .input)) (.leaf (.lit (.big 9)))

private def original : Expr :=
  .cond (.bin .orOp (.var "x" 8) (.lit (.boolean false)))
    (.bin .andOp (.lit (.boolean true)) (.var "x" 8)) (.lit (.big 9))

theorem input_lower : lower (atomExpr "x" 8) sample = some original := rfl

-- For every BigInt and Boolean the selected branch returns the operand
-- with its original payload, including values used in a truth test.
theorem input_eval (x : Value) (other : Atom → Output Value) :
    (withInput x other).eval sample = observe (if x.truth then x else .big 9) := by
  have test : ((withInput x other).eval
      (.bin .orOp (.leaf .input) (.leaf (.lit (.flag false))))).test = some x.truth := by
    change (if !x.truth then observe (.boolean false) else observe x).test = some x.truth
    cases h : x.truth with
    | false => rfl
    | true => exact congrArg some h
  rw [sample, Interpreter.eval]
  dsimp only
  rw [test]
  cases x.truth <;> rfl

theorem both (p : Program) (tr : History) (x : Value) (other : Atom → Output Value) :
    JsProof.Exec p (.eval [("x", x)] original [] tr)
      (.ret (if x.truth then x else .big 9)) tr ∧
    Exec (withInput x other) sample (observe (if x.truth then x else .big 9)) := by
  have m2 := exec_iff.mpr (input_eval x other)
  have lookup : ([("x", x)] : Env).lookup "x" = some x := rfl
  exact ⟨(input_iff lookup input_lower other).mpr m2, m2⟩

private def source : Expr :=
  .bin .andOp (.var "a" 17)
    (.cond (.var "b" 31) (.var "a" 61) (.lit (.boolean false)))

private def tree : Tree Named :=
  .bin .andOp (.leaf (.inr ("a", 17)))
    (.cond (.leaf (.inr ("b", 31))) (.leaf (.inr ("a", 61))) (.leaf (.inl (.boolean false))))

theorem positions (x y : Value) : raiseTree [("a", x), ("b", y)] source = some tree := rfl

theorem preserved (x y : Value) :
    lower (namedExpr [("a", x), ("b", y)]) tree = some source :=
  raise_lower (positions x y)

theorem all_fuel (p : Program) (tr : History) (x y : Value) (n : Nat)
    (missing : String → Nat → Output Value) :
    Agreement tr (JsProof.run p n (.eval [("a", x), ("b", y)] source [] tr))
      (drive (namedInterpreter [("a", x), ("b", y)] missing) n (.visit tree [])) :=
  raise_budget (positions x y) missing p tr n

theorem shadowing : (namedInterpreter [("x", .big 0), ("x", .big 4)]
    (fun _ _ => .prototype .length)).eval (.leaf (.inr ("x", 4))) = observe (.big 0) := rfl

theorem skip_and (p : Program) (tr : History) :
    JsProof.run p 3 (.eval [] (.bin .andOp (.lit (.big 0)) (.lit (.big 9))) [] tr) =
      .done (.ret (.big 0)) tr ∧
    drive literals 3 (.visit (.bin .andOp (.leaf (.big 0)) (.leaf (.big 9))) []) =
      some (observe (.big 0)) := ⟨rfl, rfl⟩

theorem take_and (p : Program) (tr : History) :
    JsProof.run p 3 (.eval [] (.bin .andOp (.lit (.big 1)) (.lit (.big 9))) [] tr) =
      .exhausted ∧
    drive literals 3 (.visit (.bin .andOp (.leaf (.big 1)) (.leaf (.big 9))) []) = none ∧
    JsProof.run p 4 (.eval [] (.bin .andOp (.lit (.big 1)) (.lit (.big 9))) [] tr) =
      .done (.ret (.big 9)) tr ∧
    drive literals 4 (.visit (.bin .andOp (.leaf (.big 1)) (.leaf (.big 9))) []) =
      some (observe (.big 9)) := ⟨rfl, rfl, rfl, rfl⟩

theorem skip_or (p : Program) (tr : History) :
    JsProof.run p 3 (.eval [] (.bin .orOp (.lit (.big (-5))) (.lit (.big 9))) [] tr) =
      .done (.ret (.big (-5))) tr ∧
    drive literals 3 (.visit (.bin .orOp (.leaf (.big (-5))) (.leaf (.big 9))) []) =
      some (observe (.big (-5))) := ⟨rfl, rfl⟩

-- Admission checks both subtrees, including the unreachable right operand.
theorem reject_missing : raiseTree [] (.bin .andOp (.lit (.big 0)) (.var "absent" 17)) = none ∧
    lower (namedExpr []) (.bin .andOp (.leaf (.inl (.big 0)))
      (.leaf (.inr ("absent", 17)))) = none := ⟨rfl, rfl⟩

theorem reject_extension :
    lower (atomExpr "x" 0) (.bin .orOp (.leaf (.lit (.flag true))) (.leaf (.unit false 2))) =
      none ∧
    closed (.bin .coalesce (.leaf (.big 1)) (.leaf (.big 2))) = none ∧
    closed (.neg (.leaf (.big 0))) = none ∧ raiseTree [] (.neg (.lit (.big 0))) = none ∧
    raiseTree [] (.call "f" 2 []) = none ∧
    raiseTree [] (.bin .div (.lit (.big 1)) (.lit (.big 0))) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end JsProof.Values.BridgeExamples

#print axioms JsProof.Values.Bridge.observe
#print axioms JsProof.Values.Bridge.Shared
#print axioms JsProof.Values.Bridge.Stacks
#print axioms JsProof.Values.Bridge.Related
#print axioms JsProof.Values.Bridge.Related.history
#print axioms JsProof.Values.Bridge.advance
#print axioms JsProof.Values.Bridge.step_forward
#print axioms JsProof.Values.Bridge.step_backward
#print axioms JsProof.Values.Bridge.path_forward
#print axioms JsProof.Values.Bridge.path_backward
#print axioms JsProof.Values.Bridge.history_unchanged
#print axioms JsProof.Values.Bridge.Agreement
#print axioms JsProof.Values.Bridge.same_budget
#print axioms JsProof.Values.Bridge.at_bound
#print axioms JsProof.Values.Bridge.result_iff
#print axioms JsProof.Values.Bridge.iff_exec
#print axioms JsProof.Values.Bridge.output_iff
#print axioms JsProof.Values.Bridge.lower
#print axioms JsProof.Values.Bridge.supported
#print axioms JsProof.Values.Bridge.lower_supported
#print axioms JsProof.Values.Bridge.lower_all
#print axioms JsProof.Values.Bridge.lower_sound
#print axioms JsProof.Values.Bridge.literals
#print axioms JsProof.Values.Bridge.closed
#print axioms JsProof.Values.Bridge.closed_shared
#print axioms JsProof.Values.Bridge.Named
#print axioms JsProof.Values.Bridge.namedExpr
#print axioms JsProof.Values.Bridge.namedInterpreter
#print axioms JsProof.Values.Bridge.named_shared
#print axioms JsProof.Values.Bridge.atomExpr
#print axioms JsProof.Values.Bridge.withInput
#print axioms JsProof.Values.Bridge.input_shared
#print axioms JsProof.Values.Bridge.input_iff
#print axioms JsProof.Values.Bridge.raiseTree
#print axioms JsProof.Values.Bridge.raise_lower
#print axioms JsProof.Values.Bridge.lower_raise
#print axioms JsProof.Values.Bridge.roundtrip
#print axioms JsProof.Values.Bridge.raise_exec
#print axioms JsProof.Values.Bridge.raise_budget
#print axioms JsProof.Values.BridgeExamples.input_lower
#print axioms JsProof.Values.BridgeExamples.input_eval
#print axioms JsProof.Values.BridgeExamples.both
#print axioms JsProof.Values.BridgeExamples.positions
#print axioms JsProof.Values.BridgeExamples.preserved
#print axioms JsProof.Values.BridgeExamples.all_fuel
#print axioms JsProof.Values.BridgeExamples.shadowing
#print axioms JsProof.Values.BridgeExamples.skip_and
#print axioms JsProof.Values.BridgeExamples.take_and
#print axioms JsProof.Values.BridgeExamples.skip_or
#print axioms JsProof.Values.BridgeExamples.reject_missing
#print axioms JsProof.Values.BridgeExamples.reject_extension
