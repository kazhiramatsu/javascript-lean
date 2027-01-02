import FlowFunctionResolutionCase
import Test262VariableFrame

/-!
The projected slots must be writable, enumerable and permanent.
Each initializer sees all declared variables, and every read in a
conditional observes the object after the preceding assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableFrameComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open Values (Text)
open GeneratorMeta (V key ascii num flag truth)
open VariableFrame (x y z other stringValue conditional Choices Pair Round Chain Selection)
open FunctionResolutionComposition (fill fill_eq self self_eq accessing)
open EvalObject (put put_eq)
variable {p : VariableFrame.Program} {strict : Bool} {g t : Object} {v : V}

def load (name : String) : Code Object V :=
  .read fun g => match g.own (key name) with
    | some (.data v true true false) => .done v
    | _ => .blocked "missing projected global slot"

theorem load_eq (name g) :
    effect (load name) g = (VariableFrame.lookup g name).map fun a => (a,g) := by
  rw [load,effect,VariableFrame.lookup]
  cases g.own (key name) with
  | none => rfl
  | some d =>
    cases d with
    | accessor => rfl
    | data _ w e c => cases w <;> cases e <;> cases c <;> rfl

theorem seeing {name g} {k : V → Code Object Unit} {rhs : V → Option Object}
    (tail : ∀ a, store (k a) g = rhs a) :
    store ((load name).bind k) g = (VariableFrame.lookup g name >>= rhs) := by
  rw [store_bind,load_eq]
  cases VariableFrame.lookup g name with
  | none => rfl
  | some a => exact tail a

def first (p : Choices) : Code Object Unit :=
  (fill false [x,y,z]).bind fun _ =>
    (self x).bind fun
    | .normal _ =>
      (load "__x").bind fun read =>
        (put y (conditional read (stringValue p.positive) (stringValue p.negative))).bind fun _ =>
          (load "__z").bind fun l => (load "__x").bind fun r =>
            put z (if GeneratorMeta.strict l r then num p.equal else num p.different)
    | _ => .blocked "self assignment failed"

theorem first_eq (p) : store (first p) {} = VariableFrame.before p := by
  rw [first,store_prefix (fill_eq ..),VariableFrame.before]
  apply store_on (self_eq x VariableFrame.declared)
  intro result t
  cases result with
  | normal =>
    apply seeing
    intro read
    apply store_after (put_eq ..)
    intro u
    apply seeing
    intro l
    apply seeing
    intro r
    exact put_eq ..
  | _ => rfl

def setAfter (p : Choices) : Code Object Unit :=
  (put y (flag true)).bind fun _ =>
    (load "__y").bind fun b =>
      put z (conditional b (stringValue p.first) (stringValue p.second))

theorem after_eq (p g) : store (setAfter p) g = VariableFrame.setAfter p g := by
  rw [setAfter,VariableFrame.setAfter]
  apply store_after (put_eq ..)
  intro t
  exact seeing (fun _ => put_eq ..)

end JsProof.Test262.VariableFrameComposition
