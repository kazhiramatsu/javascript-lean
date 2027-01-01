import FlowCoercionOperand

/-!
Fast primitive evaluation cannot skip a conversion of an object.
These expansions include either placement of the object, a symbol in
the other operand, and failures while parsing numeric strings.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Proxy (Agrees lift)
variable {sys : Machine} {m : Module} {s t : World}
  {op : Binary} {code : Objects.Compound.Binary} {a : Objects.Compound.Arithmetic Slots}
  {x y : Val} {r : Reply}

def ordered (m : Module) (op : Binary) (x y : Val) : Action Val :=
  Act.bind (operands m op x) fun u =>
  Act.bind (operands m op y) fun v =>
    Act.lift "binary conversion" (primitiveBinary op u v)

theorem binary_plan (absent : primitiveBinary op x y = none) :
    binaryOp m op x y = ordered m op x y := by
  rw [binaryOp,absent]
  rfl

theorem object_left (matched : Operator op code) (i : Nat) (y : Val) :
    primitiveBinary op (.object i) y = none := by
  cases matched <;> cases y <;> try rfl
  all_goals
    rename_i d
    cases d <;> try rfl
  case sub.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .sub (.object i) n) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case mul.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .mul (.object i) n) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case div.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .div (.object i) n) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case rem.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .rem (.object i) n) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case exp.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .exp (.object i) n) = none
    cases Test262.NumericText.toNumber units <;> rfl

theorem object_right (matched : Operator op code) (x : Val) (i : Nat) :
    primitiveBinary op x (.object i) = none := by
  cases matched <;> cases x <;> try rfl
  all_goals
    rename_i d
    cases d <;> try rfl
  case sub.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .sub n (.object i)) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case mul.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .mul n (.object i)) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case div.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .div n (.object i)) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case rem.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .rem n (.object i)) = none
    cases Test262.NumericText.toNumber units <;> rfl
  case exp.primitive.text units =>
    change ((Test262.NumericText.toNumber units).map number >>= fun n =>
      binary .exp n (.object i)) = none
    cases Test262.NumericText.toNumber units <;> rfl

theorem addition_plan (m : Module) (x y : Val) :
    binaryOp m .add x y = ordered m .add x y := by
  cases x with
  | object => exact binary_plan (object_left .add _ _)
  | _ =>
    cases y with
    | object => exact binary_plan (object_right .add _ _)
    | _ =>
      rw [binaryOp,ordered]
      dsimp only [operands,primitive,Act.bind,Act.pure,Plan.bind]
      split
      · rename_i _ computed; rw [computed]; rfl
      · rfl

theorem object_plan (matched : Operator op code)
    (input : (∃ i, x = .object i) ∨ (∃ j, y = .object j)) :
    binaryOp m op x y = ordered m op x y := by
  rcases input with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact binary_plan (object_left matched _ _)
  · exact binary_plan (object_right matched _ _)

end JsProof.Flow.SourceConversion
