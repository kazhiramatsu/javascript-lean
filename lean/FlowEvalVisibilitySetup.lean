import FlowEvalCellsCheck
import Test262EvalVisibilityExecute

/-!
Create the enclosing environment. The global function fixture allocates
the prototype and the function before its property is published. The
seven scenarios use different initial records and preserve the chosen
name and the outer and local frame identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalVisibilityComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open Objects.Compound
open EvalCells (Store Scope Heap localId localFrame evalId top root context inside nested enter
  outer destination owner sameHeap)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open EvalCellsComposition (reserve reserve_eq declare declare_eq publish publish_eq
  readValue readValue_eq absent absent_eq gate gate_eq instantiate instantiate_eq writeVar
  writeVar_eq compareValue compareValue_eq claim claim_eq)
open EvalVisibility (Scenario Body Test)
variable {s t u z : Store} {caller strict direct : Bool} {x : String} {v : V}
  {h : Heap} {chain : Scope} {r : Env.Record} {p : Scenario} {b : Body} {test : Test}


open EvalCellsComposition (create create_eq)

def testcase : Code Store Unit :=
  (create "testcase" .empty).bind fun f =>
    EvalCellsComposition.script.lift id (AnnexEvalComposition.globals.lift id
      (modify fun g => g.put (key "testcase") (.data f true true false)))

theorem testcase_eq : store testcase {} = some EvalVisibility.testcase := by
  rw [testcase,store_bind,create_eq]
  dsimp only [Option.bind,Bind.bind]
  rw [lift_store,lift_store,modify_eq];rfl

def start (p : Scenario) : Code Store Unit :=
  match p.test with
  | .compareTypes .. => declare "typeofInside"
  | .privateFn _ => testcase
  | .nestedVar n _ _ => testcase.bind fun _ => reserve outer p.body.name (num n)
  | .globalVar n _ => testcase.bind fun _ =>
    (declare p.body.name).bind fun _ => publish p.body.name (num n)
  | .distinct n _ _ => reserve localId p.body.name (num n)
  | .strictWrite _ => .done ()
  | .noLeak => (absent top p.body.name).bind fun clear => insist clear (.done ())

theorem start_eq (p : Scenario) : store (start p) {} = EvalVisibility.start p := by
  unfold start EvalVisibility.start
  cases p.test with
  | compareTypes => exact declare_eq ..
  | privateFn => exact testcase_eq
  | nestedVar =>
    rw [store_prefix testcase_eq]
    exact reserve_eq ..
  | globalVar =>
    rw [store_prefix testcase_eq]
    apply store_after (declare_eq ..);intro _;exact publish_eq ..
  | distinct => exact reserve_eq ..
  | strictWrite => rfl
  | noLeak =>
    rw [store_bind,absent_eq]
    dsimp only
    cases EvalCells.absent {} top p.body.name <;> rfl

def assign (b : Body) (d : Destination) : Code Store Unit :=
  match b.code with
  | .fn _ => .done ()
  | .binding n => writeVar d b.name (num n)

theorem assign_eq (b : Body) (d : Destination) (s : Store) :
    store (assign b d) s = EvalVisibility.assign b d s := by
  unfold assign EvalVisibility.assign
  cases b.code with
  | fn => rfl
  | binding => exact writeVar_eq ..

def reflects (code : EvalVisibility.Code) (v : V) : Code Store Bool :=
  match code with
  | .fn _ => EvalCellsComposition.probe v .functionType (str "function")
  | .binding n => .done (decide (v = num n))

theorem reflects_eq (code : EvalVisibility.Code) (v : V) (s : Store) :
    effect (reflects code v) s = some (EvalVisibility.reflects code s v,s) := by
  cases code with
  | fn => exact EvalCellsComposition.probe_eq ..
  | binding => rfl

end JsProof.Test262.EvalVisibilityComposition
