import FlowEvalGlobalBegin
import FlowEvalReference
import Test262EvalCellsLookup

/-!
Mutable declarative cells for direct eval. The ES5 comparison points are
JsInterpreter.v's deletion and declaration instantiation branches. In ES2025
§19.2.1.3 steps 17–18, a new cell is deletable. Reusing an existing binding
keeps its flag even when a function replaces the stored value. The VM splits
the fetch, chosen branch and heap change, with frame and name in every key.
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


def assign (k : Location) (v : V) : Code Memory Unit :=
  .read fun m => fetch (EvalCells.fetch k m) fun c =>
    .write (EvalCells.put k {c with value := v} m) (.done ())

theorem assign_eq (k : Location) (v : V) (m : Memory) :
    store (assign k v) m = EvalCells.assign k v m := by
  rw [assign,store_read,EvalCells.assign]
  exact store_lookup fun _ => rfl

def remove (k : Location) : Code Memory Bool :=
  .read fun m => fetch (EvalCells.fetch k m) fun c =>
    if c.deletable then .write (EvalCells.erase k m) (.done true) else .done false

theorem remove_eq (k : Location) (m : Memory) :
    effect (remove k) m = EvalCells.remove k m := by
  rw [remove,effect,EvalCells.remove]
  apply lookup_eq;intro c
  cases c.deletable <;> rfl

def install (k : Location) (value : Option V) : Code Memory Unit :=
  .read fun m =>
    match EvalCells.fetch k m with
    | none => .write (EvalCells.put k ⟨value.getD .undef,true⟩ m) (.done ())
    | some c =>
      match value with
      | none => .done ()
      | some v => .write (EvalCells.put k {c with value := v} m) (.done ())

theorem install_eq (k : Location) (value : Option V) (m : Memory) :
    store (install k value) m = some (EvalCells.install k value m) := by
  rw [install,store_read,EvalCells.install]
  cases EvalCells.fetch k m <;> cases value <;> rfl

theorem fresh {m : Memory} (empty : EvalCells.fetch loc m = none) (value) :
    let t := EvalCells.install loc value m
    Trace (install loc value) m () t ∧
      Trace (remove loc) t true (EvalCells.erase loc t) ∧
      EvalCells.fetch loc (EvalCells.erase loc t) = none ∧
      ∀ j, j ≠ loc → EvalCells.fetch j (EvalCells.erase loc t) = EvalCells.fetch j m := by
  dsimp only
  obtain ⟨_,deleted,absent,other⟩ := EvalCells.fresh empty value
  exact ⟨store_trace.mpr (install_eq ..),trace_iff.mpr ((remove_eq ..).trans deleted),absent,other⟩

theorem fixed {m : Memory} {old : V} (had : EvalCells.fetch loc m = some ⟨old,false⟩) (v) :
    let t := EvalCells.install loc (some v) m
    Trace (install loc none) m () m ∧ Trace (install loc (some v)) m () t ∧
      Trace (remove loc) t false t := by
  dsimp only
  refine ⟨store_trace.mpr ?_,store_trace.mpr (install_eq ..),
    trace_iff.mpr ((remove_eq ..).trans (EvalCells.fixed had v))⟩
  rw [install_eq,EvalCells.prior_var had]

def memory : Projection Memory Store :=
  projection Store.memory (fun s m => {s with memory := m})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def script : Projection AnnexEval.State Store :=
  projection Store.script (fun s st => {s with script := st})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def reserve (i : Nat) (x : String) (v : V) : Code Store Unit :=
  memory.lift id (modify (EvalCells.put ⟨i,x⟩ ⟨v,false⟩))

theorem reserve_eq (i : Nat) (x : String) (v : V) (s : Store) :
    store (reserve i x v) s = some (s.reserve i x v) := by
  rw [reserve,lift_store,modify_eq];rfl

def bindCell (i : Nat) (x : String) (value : Option V) : Code Store Unit :=
  memory.lift id (install ⟨i,x⟩ value)

theorem bindCell_eq (i : Nat) (x : String) (value : Option V) (s : Store) :
    store (bindCell i x value) s = some (s.bind i x value) := by
  rw [bindCell,lift_store,install_eq];rfl

def publish (x : String) (v : V) := script.lift id (EvalGlobalComposition.write x v)

theorem publish_eq (x : String) (v : V) (s : Store) :
    store (publish x v) s = s.publish x v := by
  rw [publish,lift_store,EvalGlobalComposition.write_eq,Store.publish]
  change (EvalGlobal.write s.script x v).map _ = _
  cases EvalGlobal.write s.script x v <;> rfl

def declare (x : String) := script.lift id (EvalGlobalComposition.declare x false)

theorem declare_eq (x : String) (s : Store) :
    store (declare x) s = s.declare x := by
  rw [declare,lift_store,EvalGlobalComposition.declare_eq,Store.declare]
  change (EvalGlobal.declare s.script x false).map _ = _
  cases EvalGlobal.declare s.script x false <;> rfl

end JsProof.Test262.EvalCellsComposition
