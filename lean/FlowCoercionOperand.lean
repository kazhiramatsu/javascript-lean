import FlowCoercionMatch
import ObjectCompoundBinary

/-!
Lift the operand stage of ApplyStringOrNumericBinaryOperator to the
Test262 order relation for the operators admitted by the reader.
The numeric codec is an explicitly checked parameter of that relation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Proxy (Agrees lift)
variable {sys : Machine} {m : Module} {s t : World}
  {op : Binary} {code : Objects.Compound.Binary} {a : Objects.Compound.Arithmetic Slots}
  {x y : Val} {r : Reply}

inductive Operator : Binary → Objects.Compound.Binary → Prop where
  | add : Operator .add .add
  | sub : Operator .sub .sub
  | mul : Operator .mul .mul
  | div : Operator .div .div
  | rem : Operator .rem .mod
  | exp : Operator .exp .exp
  | shl : Operator .shl .shl
  | shr : Operator .shr .shr
  | ushr : Operator .ushr .ushr
  | band : Operator .band .band
  | bxor : Operator .bxor .bxor
  | bor : Operator .bor .bor

def numeric : Val → Option (Objects.Completion Val)
  | .object _ => none
  | .symbol _ => some .typeError
  | .primitive .undef => some (.normal (number .nan))
  | .primitive .null => some (.normal (number .posZero))
  | .primitive (.flag b) => some (.normal (num (if b then 1 else 0)))
  | .primitive (.big n) => some (.normal (big n))
  | .primitive (.number n) => some (.normal (number n))
  | .primitive (.text v) => (Test262.NumericText.toNumber v).map fun n => .normal (number n)

theorem numeric_eq (v : Val) : (numeric v).map lift = numericValue v := by
  cases v with
  | primitive d =>
    cases d with
    | text s =>
      rw [numeric,numericValue]
      cases Test262.NumericText.toNumber s <;> rfl
    | _ => rfl
  | _ => rfl

theorem number_plan (m : Module) (x : Val) :
    numberOf m x = Act.bind (primitive m (some .number) x) fun v =>
      Act.lift "numeric conversion" (numericValue v) := by
  cases x with
  | primitive d =>
    rw [numberOf,primitive.eq_def]
    dsimp only [Act.bind,Act.pure,Plan.bind]
    cases numericValue (.primitive d) <;> rfl
  | _ => rfl

theorem pure_result {value : Option (Objects.Completion Val)} {answer : Option Reply}
    (same : value.map lift = answer) (why : String) :
    Agrees sys (Act.lift why answer) s (value.map fun c => (c,s.heap)) := by
  cases same
  cases value with
  | none => exact Agrees.stops _
  | some => exact Runs.done

theorem add_convert (a : Objects.Compound.Arithmetic Slots) (h : Heap) (x : Val) :
    Objects.Compound.convert a .add h x =
      Objects.Conversion.Exotic.run a.conversion a.symbol h none x := by
  unfold Objects.Compound.convert Objects.Compound.chain
  rw [Objects.Compound.Binary.hint]
  cases Objects.Conversion.Exotic.run a.conversion a.symbol h none x with
  | none => rfl
  | some pair =>
    obtain ⟨c,_⟩ := pair
    cases c <;> rfl

theorem operand_agrees (matched : Operator op code) (codec : a.numeric = numeric)
    (ready : Ready sys m a.conversion a.symbol s code.hint x) :
    Agrees sys (operands m op x) s (Objects.Compound.convert a code s.heap x) := by
  cases matched with
  | add => rw [add_convert]; exact agrees ready
  | sub | mul | div | rem | exp | shl | shr | ushr | band | bxor | bor =>
    rw [operands,number_plan,Objects.Compound.convert,Objects.Compound.chain]
    apply Agrees.chain (agrees ready)
    intro v h _
    rw [Objects.Compound.afterPrimitive,codec]
    exact pure_result (numeric_eq _) _

theorem operand_iff (matched : Operator op code) (codec : a.numeric = numeric)
    (ready : Ready sys m a.conversion a.symbol s code.hint x) :
    Runs sys (operands m op x) s r t ↔
      ∃ c h, Objects.Compound.Converted a code s.heap x (c,h) ∧
        r = lift c ∧ t = {s with heap := h} := by
  rw [(operand_agrees matched codec ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (Objects.Compound.convert_iff ..) Iff.rfl

end JsProof.Flow.SourceConversion
