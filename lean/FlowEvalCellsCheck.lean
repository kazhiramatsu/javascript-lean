import FlowEvalCellsEvaluate
import FlowEvalCellsMissing
import Test262EvalCellsChecks

/-!
The scalar and post-assignment checks use actual reads. The function
branch first tests callability, then calls the original saved object. It
continues only for a matching return value. These probes are read-only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalCellsComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects.Compound
open EvalCells (Store Memory Location Cell Scope Heap localId localFrame evalId top root context)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : Store} {caller strict direct : Bool} {x : String} {v : V}
  {loc : Location} {h : Heap} {chain : Scope} {r : Env.Record}
open EvalCells (FunctionBody)
variable {f : Option FunctionBody} {d : Destination}
open EvalCells (Body Change Closure ReturnState active sameHeap)
variable {b : Body} {p : EvalCells.Program} {c : Closure} {input out : ReturnState}


open AnnexEvalComposition (evaluate evaluate_eq)

def compareValue (op : Code Store V) (expected : V) : Code Store Bool :=
  .read fun s =>
    (snapshot s op).bind fun option => .done (decide (option.map Prod.fst = some expected))

theorem compareValue_eq {op : Code Store V} {result : Option V}
    (eq : effect op s = result.map fun a => (a,s)) (v : V) :
    effect (compareValue op v) s = some (decide (result = some v),s) := by
  rw [compareValue,effect,sequence,snapshot_eq,eq]
  cases result <;> rfl

def probe (v : V) (test : AnnexEval.Test) (expected : V) :=
  compareValue (script.lift id (evaluate v test)) expected

theorem probe_eq (v : V) (test : AnnexEval.Test) (expected : V) (s : Store) :
    effect (probe v test expected) s =
      some (decide (AnnexEval.evaluate s.script v test = some expected),s) := by
  apply compareValue_eq
  rw [lift_eq,evaluate_eq]
  dsimp only [script,projection]
  cases AnnexEval.evaluate s.script v test <;> rfl

def assertion (p : EvalCells.Program) (v : V) : Code Store Bool :=
  match p.body.decl,p.expected with
  | .variableX,n => .done (decide (v = EvalGlobal.scalar n))
  | .functionF _,some n =>
    (probe v .functionType (str "function")).bind fun yes =>
      if yes then probe v .call (num n) else .done false
  | _,_ => .done false

theorem assertion_eq (p : EvalCells.Program) (v : V) (s : Store) :
    effect (assertion p v) s = some (EvalCells.assertion p s v,s) := by
  unfold assertion EvalCells.assertion
  cases p.body.decl with
  | variableX => rfl
  | functionF n =>
    cases p.expected with
    | none => rfl
    | some k =>
      dsimp only
      rw [sequence,probe_eq]
      cases (decide (AnnexEval.evaluate s.script v .functionType = some (str "function"))) with
      | false => rfl
      | true => exact probe_eq ..

def assignmentCheck (p : EvalCells.Program) : Code Store Bool :=
  match p.body.change,p.changed with
  | .overwrite _,some n => compareValue (readValue top root "postAssignment") (num n)
  | .overwrite _,none => .done false
  | _,_ => .done p.changed.isNone

theorem assignmentCheck_eq (p : EvalCells.Program) (s : Store) :
    effect (assignmentCheck p) s = some (EvalCells.assignmentCheck p s,s) := by
  unfold assignmentCheck EvalCells.assignmentCheck
  cases p.body.change with
  | overwrite n =>
    cases p.changed with
    | none => rfl
    | some k => exact compareValue_eq (readValue_eq ..) _
  | _ => rfl

def callback (b : Body) (escaped : Option Closure) : Code Store Closure :=
  match b.change,escaped with
  | .deletion,some c =>
    (compareValue (readValue top root "postDeletion") (.object c.id)).bind fun hit =>
      insist hit (.done c)
  | .deletion,none => .blocked "missing escaping closure"
  | _,none => capture top b.name ""
  | _,_ => .blocked "unexpected escaping closure"

theorem callback_eq (b : Body) (out : ReturnState) :
    effect (callback b out.escaped) out.store = EvalCells.callback b out := by
  unfold callback EvalCells.callback
  cases b.change with
  | deletion =>
    cases out.escaped with
    | none => rfl
    | some c =>
      dsimp only
      rw [sequence,compareValue_eq (readValue_eq ..)]
      by_cases hit : EvalCells.readValue out.store top root "postDeletion" = some (.object c.id)
      · rw [decide_eq_true hit,guard,ite_eq_left hit];rfl
      · rw [decide_eq_false hit,guard,ite_eq_right hit];rfl
  | _ =>
    cases out.escaped with
    | none => exact capture_eq ..
    | some => rfl

def invoke (c : Closure) : Code Store Heap :=
  .read fun s => insist (s.script.functions.role c.id).callable <|
    missing (.frame EvalCells.callId :: c.chain) c.name

theorem invoke_eq (c : Closure) (s : Store) :
    effect (invoke c) s = (EvalCells.invoke c s).map fun h => (h,s) := by
  rw [invoke,effect,EvalCells.invoke]
  cases (s.script.functions.role c.id).callable with
  | false => rfl
  | true => exact missing_eq ..

end JsProof.Test262.EvalCellsComposition
