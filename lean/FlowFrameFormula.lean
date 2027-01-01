import Test262FrameValues
import FlowLinearQuery
import FlowLinearOptional

/-! A callback condition reads the bound frame. Compound operands are
evaluated in source order and a false operand prevents further reads. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear.Query (eval)

def operand (f : Frame) (h : Realm) : Operand → Flow.Linear.Query.Op V
  | .scalar s => fetch s.eval fun d => .done (.primitive d)
  | .subject x => fetch (x.eval f h) .done
  | .read b p => fetch (b.eval f h) fun
    | .object i => fetch (p.eval f h) fun k => fetch (FrameScripts.read h i k) .done
    | _ => .blocked "property base"
  | .valueOf x => fetch (x.eval f h) fun v => fetch (valueOf h v) .done
  | .tag x => fetch (x.eval f h) fun v => fetch (tag h v) .done
  | .typeOf x => fetch (x.eval f h) fun v =>
      .done (CallbackScripts.stringValue (CallbackScripts.typeName (effects h) v))

theorem operand_eq (f : Frame) (h : Realm) (x : Operand) :
    eval (operand f h x) = x.eval f h := by
  cases x with
  | subject => exact Flow.Linear.Query.read _
  | scalar | typeOf =>
    rw [operand,Operand.eval,Flow.Linear.Query.lookup]
    apply continue_eq; intro; rfl
  | read =>
    rw [operand,Operand.eval,Flow.Linear.Query.lookup]
    apply continue_eq; intro v
    cases v with
    | object =>
      dsimp only
      rw [Flow.Linear.Query.lookup]
      apply continue_eq; intro; exact Flow.Linear.Query.read _
    | _ => rfl
  | valueOf | tag =>
    rw [operand,Operand.eval,Flow.Linear.Query.lookup]
    apply continue_eq; intro; exact Flow.Linear.Query.read _

def combine (op : CallbackScripts.Operator) (x y : V) : Option V :=
  match op with
  | .strict _ | .add => op.eval x y
  | _ => do
    let .primitive (.number _) := x | none
    let .primitive (.number _) := y | none
    op.eval x y

def condition (f : Frame) (h : Realm) : Test → Flow.Linear.Query.Op V
  | .leaf x => operand f h x
  | .binary op l r =>
    (operand f h l).bind fun x => (operand f h r).bind fun y =>
      fetch (combine op x y) .done
  | .instanceOf b p =>
    (operand f h b).bind fun v => fetch (FrameScripts.instanceOf h p v) fun result =>
      .done (boolean result)

theorem condition_eq (f : Frame) (h : Realm) (t : Test) :
    eval (condition f h t) = t.eval f h := by
  cases t with
  | leaf => exact operand_eq _ _ _
  | binary op l r =>
    rw [condition,Test.eval,Flow.Linear.Query.bind,operand_eq]
    apply continue_eq; intro x
    rw [Flow.Linear.Query.bind,operand_eq]
    apply continue_eq; intro y
    rw [Flow.Linear.Query.read]
    cases op <;> rfl
  | instanceOf =>
    rw [condition,Test.eval,Flow.Linear.Query.bind,operand_eq]
    apply continue_eq; intro
    rw [Flow.Linear.Query.lookup]
    apply continue_eq; intro; rfl

def part (f : Frame) (h : Realm) (p : Part) : Flow.Linear.Query.Op V :=
  (condition f h p.test).bind fun v => .done (if p.negate then boolean (!truth v) else v)

theorem part_eq (f : Frame) (h : Realm) (p : Part) :
    eval (part f h p) = p.eval f h := by
  rw [part,Part.eval,Flow.Linear.Query.bind,condition_eq]
  apply continue_eq; intro; rfl

def rest (f : Frame) (h : Realm) (v : V) : List Part → Flow.Linear.Query.Op V
  | [] => .done v
  | p::ps => if truth v then (part f h p).bind fun w => rest f h w ps else .done v

theorem rest_eq (f : Frame) (h : Realm) (v : V) (ps : List Part) :
    eval (rest f h v ps) = conjunction f h v ps := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [rest,conjunction]
    cases truth v with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,Flow.Linear.Query.bind,part_eq]
      exact continue_eq ih

def formula (f : Frame) (h : Realm) (e : FrameScripts.Formula) : Flow.Linear.Query.Op V :=
  (part f h e.first).bind fun v => rest f h v e.rest

theorem formula_eq (f : Frame) (h : Realm) (e : FrameScripts.Formula) :
    eval (formula f h e) = e.eval f h := by
  rw [formula,FrameScripts.Formula.eval,Flow.Linear.Query.bind,part_eq]
  apply continue_eq; intro; exact rest_eq _ _ _ _

end JsProof.Test262.FrameComposition
