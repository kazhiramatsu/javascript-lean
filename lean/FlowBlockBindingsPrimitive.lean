import FlowBlockBindingsClosure

/-!
Evaluate the left operand before the right. Store writes follow the
entire right hand side. Return, throw and control transfer are distinct
from a failed lookup or assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockBindingsComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open BlockBindings (State Cmd Op Exit Binder Literal restore)
open EvalLexical (select)
variable {s t u : State} {cmd : Cmd} {op : Op} {c : Exit} {x : String} {v : V}
  {p : BlockBindings.Program} {strict : Bool}

open BlockBindings (Atom)
def operand : Atom → Code State V
  | .name name => load name
  | .literal lit => .done lit.val

theorem operand_eq (a s) : effect (operand a) s = (a.eval s).map fun z => (z,s) := by
  cases a with
  | name name => exact load_eq name s
  | literal => rfl

def expression : BlockBindings.Expr → Code State V
  | .atom a => operand a
  | .add a b => (operand a).bind fun left => (operand b).bind fun right =>
      fetch (ObjectBox.plus left right) .done

theorem expression_eq (e s) :
    effect (expression e) s = (e.eval s).map fun z => (z,s) := by
  cases e with
  | atom a => exact operand_eq a s
  | add a b =>
    rw [expression,sequence,operand_eq,BlockBindings.Expr.eval]
    cases a.eval s with
    | none => rfl
    | some left =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [sequence,operand_eq]
      cases b.eval s with
      | none => rfl
      | some right =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        cases ObjectBox.plus left right <;> rfl

abbrev Work := Code State Exit

def normal (a : Code State Unit) : Work := a.bind fun _ => .done .normal

theorem normal_eq (a : Code State Unit) (s) :
    effect (normal a) s = (store a s >>= fun t => some (.normal,t)) := resume ..

def primitive : BlockBindings.Op → Work
  | .skip => .done .normal
  | .init name rhs => (expression rhs).bind fun value => normal (init name value)
  | .write name rhs => (expression rhs).bind fun value => normal (assign name value)
  | .check name lit => normal (checkValue name lit.val)
  | .fail => .blocked "reached the failing assertion"
  | .allocate => normal allocate
  | .publish => normal publish
  | .raise lit => .done (.thrown lit.val)
  | .ret rhs => (expression rhs).bind fun value => .read fun t =>
    .write {t with log := .returned value :: t.log} (.done (.returned value))
  | .jump cont name => .done (.jump cont name)

theorem primitive_eq (op s) : effect (primitive op) s = BlockBindings.primitive s op := by
  cases op with
  | skip | fail | raise | jump => rfl
  | init name rhs =>
    rw [primitive,sequence,expression_eq,BlockBindings.primitive]
    cases rhs.eval s with
    | none => rfl
    | some value =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [normal_eq,init_eq];rfl
  | write name rhs =>
    rw [primitive,sequence,expression_eq,BlockBindings.primitive]
    cases rhs.eval s with
    | none => rfl
    | some value =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [normal_eq,assign_eq];rfl
  | check => rw [primitive,normal_eq,checkValue_eq];rfl
  | allocate => rw [primitive,normal_eq,allocate_eq];rfl
  | publish => rw [primitive,normal_eq,publish_eq];rfl
  | ret rhs =>
    rw [primitive,sequence,expression_eq,BlockBindings.primitive]
    cases rhs.eval s <;> rfl

end JsProof.Test262.BlockBindingsComposition
