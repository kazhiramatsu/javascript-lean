import FlowCoercionOrder

/-!
The conversion order theorem applies to arbitrary user-defined hooks,
including those that write to the other operand. Its only arithmetic
premise concerns the two final primitives in a successful pair. A failed
left conversion requires no facts about the right operand or arithmetic.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Proxy (Agrees lift)
variable {sys : Machine} {m : Module} {s t : World}
  {op : Binary} {code : Objects.Compound.Binary} {a : Objects.Compound.Arithmetic Slots}
  {x y : Val} {r : Reply}

structure ArithmeticReady (sys : Machine) (m : Module) (a : Objects.Compound.Arithmetic Slots)
    (s : World) (op : Binary) (code : Objects.Compound.Binary) (x y : Val) : Prop where
  matched : Operator op code
  codec : a.numeric = numeric
  first : Ready sys m a.conversion a.symbol s code.hint x
  second : ∀ v h, Objects.Compound.Converted a code s.heap x (.normal v,h) →
    Ready sys m a.conversion a.symbol {s with heap := h} code.hint y
  compute : ∀ v h w t, Objects.Compound.Converted a code s.heap x (.normal v,h) →
    Objects.Compound.Converted a code h y (.normal w,t) →
    (a.compute code v w).map lift = primitiveBinary op v w

theorem ordered_agrees (ready : ArithmeticReady sys m a s op code x y) :
    Agrees sys (ordered m op x y) s (Objects.Compound.calculate a code s.heap x y) := by
  unfold ordered Objects.Compound.calculate Objects.Compound.chain
  apply Agrees.chain (operand_agrees ready.matched ready.codec ready.first)
  intro v h left
  have one := (Objects.Compound.convert_iff ..).mp left
  have second := ready.second v h one
  apply Agrees.chain (operand_agrees ready.matched ready.codec second)
  intro w u right
  have two := (Objects.Compound.convert_iff ..).mp right
  exact pure_result (ready.compute v h w u one two) _

theorem calculate_iff (ready : ArithmeticReady sys m a s op code x y)
    (active : op = .add ∨ (∃ i, x = .object i) ∨ (∃ i, y = .object i)) :
    Runs sys (binaryOp m op x y) s r t ↔
      ∃ c h, Objects.Compound.Calculated a code s.heap x y (c,h) ∧
        r = lift c ∧ t = {s with heap := h} := by
  have plan : binaryOp m op x y = ordered m op x y := by
    rcases active with rfl | input
    · exact addition_plan _ _ _
    · exact object_plan ready.matched input
  rw [plan,(ordered_agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (Objects.Compound.calculate_iff ..) Iff.rfl

theorem left_failure (matched : Operator op code)
    (active : (∃ i, x = .object i) ∨ (∃ j, y = .object j))
    {fault : Abrupt} (failed : Runs sys (operands m op x) s (.error fault) t) :
    Runs sys (binaryOp m op x y) s (.error fault) t := by
  rw [object_plan matched active,ordered]
  exact failed.aborted

end JsProof.Flow.SourceConversion
