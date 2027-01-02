import FlowEvalCellsDispatch
import Test262EvalCellsRun

/-!
Reserve the script's required variables in order. The optional prior
variable occupies a fixed caller slot. A later reassignment or deletion
resolves the owner again and can only touch that record.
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


def second : Change → Code Store Unit
  | .untouched => .done ()
  | .deletion => declare "postDeletion"
  | .overwrite _ => declare "postAssignment"

theorem second_eq (change : Change) (s : Store) :
    store (second change) s = EvalCells.reserveSecond change s := by
  cases change with
  | untouched => rfl
  | _ => exact declare_eq ..

def start (p : EvalCells.Program) : Code Store Unit :=
  (declare "initial").bind fun _ =>
   (second p.body.change).bind fun _ =>
    (if p.initiallyNull then publish "initial" (.primitive .null) else .done ()).bind fun _ =>
      match p.prior with
      | none => .done ()
      | some n => reserve localId p.body.name (num n)

theorem start_eq (p : EvalCells.Program) : store (start p) {} = EvalCells.start p := by
  unfold start
  rw [EvalCells.start]
  apply store_after (declare_eq ..)
  intro s
  apply store_after (second_eq ..)
  intro t
  have first : store (if p.initiallyNull then publish "initial" (.primitive .null) else .done ()) t =
      (if p.initiallyNull then t.publish "initial" (.primitive .null) else some t) := by
    cases p.initiallyNull
    · rfl
    · exact publish_eq ..
  rw [store_then,first]
  cases p.initiallyNull
  · cases p.prior with
    | none => rfl
    | some n => exact reserve_eq ..
  · rw [ite_eq_left rfl,ite_eq_left rfl]
    apply continue_eq;intro u
    cases p.prior with
    | none => rfl
    | some n => exact reserve_eq ..

def capture (chain : Scope) (x label : String) : Code Store Closure :=
  (script.lift id (AnnexEvalComposition.functions.lift id
    (GeneratorMetaComposition.ordinary label))).bind fun i => .done ⟨i,chain,x⟩

theorem capture_eq (chain : Scope) (x label : String) (s : Store) :
    effect (capture chain x label) s = some (EvalCells.capture s chain x label) := by
  rw [capture,sequence,lift_eq,lift_eq,GeneratorMetaComposition.ordinary_eq];rfl

def onOwner (chain : Scope) (r : Env.Record) (x : String) (next : Code Store Unit) :
    Code Store Unit :=
  .read fun s => (isolate s.heap (claim (context x) chain r)).bind fun result =>
    insist (sameHeap result.2 s.heap) next

theorem onOwner_eq (chain : Scope) (r : Env.Record) (x : String)
    (next : Code Store Unit) (s : Store) :
    store (onOwner chain r x next) s = (do
      let owner ← WithEval.claim (context x) chain r s.heap
      guard (sameHeap owner s.heap)
      store next s) := by
  rw [onOwner,store_read,store_bind,isolate_eq,store_effect,claim_eq]
  cases WithEval.claim (context x) chain r s.heap with
  | none => rfl
  | some h => exact store_test ..

def writeLocal (x : String) (v : V) : Code Store Unit :=
  onOwner active localFrame x (writeVar .caller x v)

theorem writeLocal_eq (x : String) (v : V) (s : Store) :
    store (writeLocal x v) s = s.writeLocal x v := by
  rw [writeLocal,onOwner_eq,Store.writeLocal]
  apply continue_eq;intro _
  apply continue_eq;intro _
  exact writeVar_eq ..

def deleteLocal (x : String) : Code Store Unit :=
  onOwner active localFrame x <|
    (memory.lift id (remove ⟨localId,x⟩)).bind fun deleted => insist deleted (.done ())

theorem deleteLocal_eq (x : String) (s : Store) :
    store (deleteLocal x) s = s.deleteLocal x := by
  rw [deleteLocal,onOwner_eq,Store.deleteLocal]
  apply continue_eq;intro _
  apply continue_eq;intro _
  rw [store_bind,lift_eq,remove_eq]
  dsimp only [memory,projection]
  cases EvalCells.remove ⟨localId,x⟩ s.memory with
  | none => rfl
  | some z =>
    obtain ⟨b,_⟩ := z
    cases b <;> rfl

theorem deleted (ok : Trace (deleteLocal x) s () t) :
    Trace (claim (context x) active localFrame) s.heap () s.heap ∧
    EvalCells.fetch ⟨localId,x⟩ t.memory = none ∧ t.script = s.script ∧
    ∀ k, k ≠ ⟨localId,x⟩ → EvalCells.fetch k t.memory = EvalCells.fetch k s.memory := by
  rw [Trace,store_trace,deleteLocal_eq] at ok
  obtain ⟨owner,rest⟩ := EvalCells.deleted ok
  exact ⟨claim_iff.mpr owner,rest⟩

end JsProof.Test262.EvalCellsComposition
