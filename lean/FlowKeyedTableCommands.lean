import FlowKeyedTableEval
import FlowLinearChange

/-!
Commands preserve the actual state computed by the expression
even for an expected exception. Compare the right side in the
state returned by the left, not the original state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


def normalOnly (e : KeyedTable.Expr) : Plan V :=
  (expression e).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt expression"

theorem normal_eq (s : KeyedTable.State) (e : KeyedTable.Expr) :
    effect (normalOnly e) s = normal s e := by
  rw [normalOnly,Flow.Linear.sequence,expression_eq,normal]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out <;> rfl

def instancePlan (s : KeyedTable.State) (x : String) (b : Brand) : Query.Op Bool :=
  fetch (bound s x) fun id =>
    fetch (ObjectBox.read s.heap (ctor b) (key "prototype")) fun
      | .object p => fetch (Lineage.contains s.heap id p) .done
      | _ => .blocked "expected object prototype"

theorem instance_eq (s : KeyedTable.State) (x : String) (b : Brand) :
    Query.eval (instancePlan s x b) = belongs s x b := by
  rw [instancePlan,Query.lookup,belongs]
  apply continue_eq;intro id
  rw [Query.lookup]
  apply continue_eq
  intro v
  cases v with
  | object _ => exact Query.read _
  | _ => rfl

def command : Command → Plan Unit
  | .bind b x e => .read fun s =>
    insist (writable s b x) <|
      (normalOnly e).bind fun v => .read fun t => .write (assign t b x v) (.done ())
  | .run e => (normalOnly e).bind fun _ => .done ()
  | .same equal a b =>
    (normalOnly a).bind fun v =>
    (normalOnly b).bind fun w =>
    insist (decide (decide (v = w) = equal)) (.done ())
  | .truth positive e =>
    (normalOnly e).bind fun v => insist (asserted positive v) (.done ())
  | .belongs x b => .read fun s =>
    (isolate () (instancePlan s x b)).bind fun result => insist result.1 (.done ())
  | .raises e => (expression e).bind fun
    | .typeError => .done ()
    | _ => .blocked "expected TypeError"

theorem command_eq (s : KeyedTable.State) (cmd : Command) :
    store (command cmd) s = run s cmd := by
  cases cmd with
  | bind b x e =>
    rw [command,store_read,store_test,run]
    apply continue_eq
    intro _
    apply store_on (normal_eq ..)
    intro _ _;rfl
  | run e =>
    rw [command,run]
    apply store_on (normal_eq ..)
    intro _ _;rfl
  | same eq a b =>
    rw [command,run]
    apply store_on (normal_eq ..)
    intro _ _
    apply store_on (normal_eq ..)
    intro _ _
    rw [store_test];rfl
  | truth positive e =>
    rw [command,run]
    apply store_on (normal_eq ..)
    intro _ _
    rw [store_test];rfl
  | belongs x b =>
    rw [command,store_read,store_bind,isolate_eq,Query.result,instance_eq,run]
    cases belongs s x b with
    | none => rfl
    | some b => cases b <;> rfl
  | raises e =>
    rw [command,run,raises]
    apply store_on (expression_eq ..)
    intro r _;cases r <;> rfl

theorem command_iff {x : Command} : Trace (command x) s () t ↔ Step s t x := by
  rw [Trace,store_trace,command_eq,step_iff]

end JsProof.Test262.KeyedTableComposition
