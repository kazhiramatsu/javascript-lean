import JFlowCallArguments

/-!
Compose arithmetic and logical operators around proved calls. An
argument can fail inside either operand. A short circuit only needs the
execution of the selected operand.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.CallLift
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers
variable {m : Module} {keys : List String} {a b : Flow.Expr} {op : Binary}
  {code : Code} {u : Unary} {tag : BinaryScript.Unary}

def unary (pair : Prefix u tag) (arg : Calculation m keys a) :
    Calculation m keys (.unary u a) where
  compute f := step (arg.compute f) (signed tag)
  runs := by
    intro cs allowed s input localFrame
    have ran := arg.runs allowed localFrame
    rw [eval,evaluate,Runs.force_bind_iff]
    cases got : arg.compute input with
    | error err =>
      rw [got] at ran
      exact Application.stop ran
    | ok x =>
      rw [got] at ran
      apply ran.thenDo
      cases pair <;> exact .done

def numeric (pair : SourceConversion.Operator op code)
    (left : Calculation m keys a) (right : Calculation m keys b)
    (bounded : ∀ f y, right.compute f = .ok y → fits code y = true) :
    Calculation m keys (.binary op a b) where
  compute f := step (left.compute f) fun x => step (right.compute f) fun y => Integers.calculate x y code
  runs := by
    intro cs allowed s input localFrame
    have l := left.runs allowed localFrame
    rw [eval,evaluate,Runs.force_bind_iff]
    cases first : left.compute input with
    | error err =>
      rw [first] at l
      exact Application.stop l
    | ok x =>
      rw [first] at l
      apply l.thenDo
      rw [Flow.combine,pair.eager]
      have r := right.runs allowed localFrame
      cases second : right.compute input with
      | error err =>
        rw [second] at r
        exact Application.stop r
      | ok y =>
        rw [second] at r
        apply r.thenDo
        refine (Arithmetic.source pair (.int x) (.int y)).mpr ⟨?_,rfl⟩
        rw [← Arithmetic.integer pair,Integers.run (bounded input _ second)]
        rfl

def bounded (code : Code) (right : Calculation m keys b) : Bool :=
  match code with
  | .shl | .shr | .exp => right.literal.any fun i => fits code i.val
  | _ => true

theorem fits_right {right : Calculation m keys b} (safe : bounded code right = true)
    (input : InputsByName) (x : Int) (returned : right.compute input = .ok x) :
    fits code x = true := by
  have fixed (test : (right.literal.any fun i => fits code i.val) = true) : fits code x = true := by
    cases lit : right.literal with
    | none => rw [lit] at test; cases test
    | some z =>
      have eq := (z.property input).symm.trans returned
      cases eq
      rwa [lit] at test
  cases code <;> first | rfl | exact fixed safe

def arithmetic (pair : SourceConversion.Operator op code)
    (left : Calculation m keys a) (right : Calculation m keys b) :
    Option (Calculation m keys (.binary op a b)) :=
  if safe : bounded code right then some (numeric pair left right (fits_right safe)) else none

def choice (isAnd : Bool) (left : Calculation m keys a) (right : Calculation m keys b) :
    Calculation m keys (.binary (if isAnd then .andOp else .orOp) a b) where
  compute f := step (left.compute f) fun x =>
    if decide (x ≠ 0) = isAnd then right.compute f else .ok x
  runs := by
    intro cs allowed s input localFrame
    have l := left.runs allowed localFrame
    rw [eval,evaluate,Runs.force_bind_iff]
    cases first : left.compute input with
    | error err =>
      rw [first] at l
      exact Application.stop l
    | ok x =>
      rw [first] at l
      apply l.thenDo
      have test : Flow.truth (big x) = decide (x ≠ 0) := Comma.truth _
      dsimp only [step]
      cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
        rw [Flow.combine,shortCircuit,test] <;> cases decide (x ≠ 0) <;>
        first | exact .done | exact right.runs allowed localFrame

end JsProof.JSCert.FlowBridge.CallLift
