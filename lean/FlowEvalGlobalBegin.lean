import FlowEvalGlobalAccess
import Test262EvalGlobalInstall

/-!
Allocate the ordinary realm once, reserve the outer bindings,
initialize the prior value and create any existing property. The
projection of each step keeps the same function world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalGlobalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store globals readGlobal
  readGlobal_eq)
variable {s t u w z : State} {caller strict direct : Bool} {x : String} {v : V}
open EvalGlobal (Scenario Claim Prior Attributes)
variable {p : Scenario} {program : EvalGlobal.Code} {claim : Claim}


def declare (x : String) (deletable : Bool) :=
  globals.lift id (AnnexEvalComposition.declare (key x) deletable)

theorem declare_eq (x : String) (del : Bool) (s : State) :
    store (declare x del) s = EvalGlobal.declare s x del := by
  rw [declare,lift_store,AnnexEvalComposition.declare_eq,EvalGlobal.declare]
  dsimp only [globals,projection]
  cases LexicalDynamic.declare s.globals (key x) del <;> rfl

theorem create_eq (a : Attributes) (s : State) :
    store (define "f" a.fields) s = EvalGlobal.create a s := by
  rw [define_eq,EvalGlobal.create]
  cases Objects.Properties.define s.globals (key "f") a.fields <;> rfl

def reserve : Prior → Code State Unit
  | .binding _ => declare "x" false
  | _ => .done ()

theorem reserve_eq (prior : Prior) (s : State) :
    store (reserve prior) s = EvalGlobal.reserve prior s := by
  cases prior with
  | binding => exact declare_eq ..
  | _ => rfl

def fill (prior : Prior) : Code State Unit :=
  match prior with
  | .absent => .done ()
  | .binding n => write "x" (num n)
  | .property a => define "f" a.fields

def setup (p : Scenario) : Code State Unit :=
  AnnexPropertyComposition.global.bind fun _ =>
    (declare "initial" false).bind fun _ =>
      (reserve p.prior).bind fun _ =>
        (if p.nul then write "initial" (.primitive .null) else (.done () : Code State Unit)).bind
          fun _ => fill p.prior

theorem setup_eq (p : Scenario) :
    store (setup p) {} = EvalGlobal.begin p := by
  rw [setup,store_prefix (AnnexPropertyComposition.global_eq ..),EvalGlobal.begin]
  apply store_after (declare_eq ..)
  intro s
  apply store_after (reserve_eq ..)
  intro t
  have start :
      store (if p.nul then write "initial" (.primitive .null) else .done ()) t =
      (if p.nul then EvalGlobal.write t "initial" (.primitive .null) else some t) := by
    cases p.nul with
    | false => rfl
    | true => exact write_eq ..
  rw [store_then,start]
  cases p.nul <;> dsimp only
  all_goals
    apply continue_eq
    intro u
    cases p.prior with
    | absent => rfl
    | binding => exact write_eq ..
    | property => exact create_eq ..

theorem setup_iff :
    Trace (setup p) {} () s ↔ EvalGlobal.begin p = some s := by
  rw [Trace,store_trace,setup_eq]

end JsProof.Test262.EvalGlobalComposition
