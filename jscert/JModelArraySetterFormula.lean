import JModelArraySetterGetter

/-! Evaluate the callback's operands with its bound formals and current
heap. In this profile reads inside callback expressions use the ordinary
getter operations. Only the enclosing traversal replaces Get. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open Test262.CallbackScripts (Frame Table Part Operand)
open Objects.ArrayCallback (Invocation boolean truth)
variable {f : Frame} {fs : Table} {c : CallbackScripts.Call}

open CallbackScripts (stringValue typeName)

def operand (f : Frame) : Operand → Code V
  | .scalar s => fetch s.eval fun d => .done (.primitive d)
  | .name n => .read fun h => fetch (f.lookup h n) .done
  | .argCount => .done (ArrayCallback.indexValue f.call.args.length)
  | .receiver =>
    match f.call.thisArg with
    | .object i => .done (.object i)
    | _ => .blocked "unsupported callback receiver"
  | .typeOf n => .read fun h => fetch (f.lookup h n) fun v => .done (stringValue (typeName h v))
  | .tag n => .read fun h => fetch (f.lookup h n) fun v =>
      .done (stringValue ("[object " ++ CallbackScripts.tag h v ++ "]"))
  | .read name key => .read fun h => fetch (f.reference h name key) fun ref =>
      (SearchEffects.HookFlow.load ref.1 ref.2).bind fun
      | .normal x => .done x
      | _ => .blocked "callback operand read failed"

theorem operand_effect (f a h) : effect (operand f a) h = Operand.eval f h a := by
  cases a with
  | scalar => rw [operand,Operand.eval]; apply Reads.visit; intro; rfl
  | name | typeOf | tag => rw [operand,effect,Operand.eval]; apply Reads.visit; intro; rfl
  | argCount => rfl
  | receiver => rw [operand,Operand.eval]; cases f.call.thisArg <;> rfl
  | read =>
    rw [operand,effect,Operand.eval]
    apply Reads.visit
    rintro ⟨i,k⟩
    apply receiving (SearchEffects.HookFlow.load_effect i k h)
    intro out t
    cases out <;> rfl

def test (f : Frame) : CallbackScripts.Test → Code V
  | .leaf a => operand f a
  | .binary op a b => (operand f a).bind fun x =>
      (operand f b).bind fun y => fetch (op.eval x y) .done
  | .instanceOf a kind => (operand f a).bind fun x =>
      .read fun t => fetch (kind.test t x) fun ok => .done (boolean ok)

theorem test_effect (f a h) : effect (test f a) h = CallbackScripts.Test.eval f h a := by
  cases a with
  | leaf b => exact operand_effect f b h
  | binary op a b =>
    rw [test,CallbackScripts.Test.eval]
    apply receiving (operand_effect f a h)
    intro x u
    apply receiving (operand_effect f b u)
    intro y t
    apply Reads.visit
    intro
    rfl
  | instanceOf a kind =>
    rw [test,CallbackScripts.Test.eval]
    apply receiving (operand_effect f a h)
    intro v t
    rw [effect]
    apply Reads.visit
    intro
    rfl

def part (f : Frame) (p : Part) : Code V :=
  (test f p.test).bind fun x => .done (if p.negated then boolean (!truth x) else x)

theorem part_effect (f a h) : effect (part f a) h = Part.eval f h a := by
  rw [part,Part.eval]
  apply receiving (test_effect f a.test h)
  intros
  rfl

def formula (f : Frame) (p : CallbackScripts.Formula) : Code V :=
  (part f p.left).bind fun x =>
    match p.rest with
    | none => .done x
    | some (andOp,b) => if truth x == andOp then part f b else .done x

theorem formula_effect (f p h) : effect (formula f p) h = CallbackScripts.Formula.eval f h p := by
  rw [formula,CallbackScripts.Formula.eval]
  apply receiving (part_effect f p.left h)
  intro x t
  rcases p.rest with _|⟨op,b⟩
  · rfl
  · dsimp only
    cases truth x == op
    · rfl
    · exact part_effect f b t

end JsProof.JSCert.Registered.ArraySetterVM
