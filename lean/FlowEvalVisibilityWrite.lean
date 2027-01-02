import FlowEvalVisibilityExecute
import FlowClassProjection
import Test262EvalVisibilityWrite

/-!
A strict unresolvable assignment evaluates the numeric RHS before
PutValue raises ReferenceError. This callback does not create a global.
The error heap extends the prior heap and retains the complete cell store.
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
open Flow.Linear.Query (Reads Observes)
variable {n : Nat}


open EvalVisibility (FailedWrite strictScope)
open AnnexConflictComposition (resolve resolution)

def raised (h : Heap) (v : V) : Code Store (V × Heap) :=
  match (context "x" true).referenceError h with
  | (.object i,t) => (EvalCellsComposition.validate "x" i t).bind fun result => .done (v,result)
  | _ => .blocked "error object expected"

theorem validate_eq (t : Heap) (i : Nat) (v : V) (s : Store) :
    Reads s ((EvalCellsComposition.validate "x" i t).bind fun result => .done (v,result)) (do
      let (.normal ctor,w) ← Objects.get (context "x").calls t i (key "constructor")
        (.object i) t.nodes.length | none
      guard (ctor = .object EvalCells.ctor)
      guard (sameHeap w t)
      pure (v,t)) := by
  rw [Reads,sequence,EvalCellsComposition.validate_eq]
  cases Objects.get (context "x").calls t i (key "constructor") (.object i) t.nodes.length with
  | none => rfl
  | some result =>
    obtain ⟨status,w⟩ := result
    cases status with
    | normal ctor =>
      dsimp only [Option.bind,Bind.bind]
      cases (guard (ctor = .object EvalCells.ctor) : Option Unit) <;>
        cases (guard (sameHeap w t) : Option Unit) <;> rfl
    | _ => rfl

theorem raised_eq (h : Heap) (v : V) (s : Store) :
    Reads s (raised h v) (do
      let (.object i,t) := (context "x" true).referenceError h | none
      let (.normal ctor,w) ← Objects.get (context "x" true).calls t i (key "constructor")
        (.object i) t.nodes.length | none
      guard (ctor = .object EvalCells.ctor)
      guard (sameHeap w t)
      pure (v,t)) :=
  validate_eq (EvalCells.reference h).2 h.nodes.length v s

def throwWrite (n : Nat) : Code Store (V × Heap) :=
  .read fun s =>
    (isolate s.heap (resolve (context "x" true) strictScope)).bind fun
      | (.normal none,h) =>
        insist (sameHeap h s.heap) ((.done (num n) : Code Store V).bind (raised h))
      | _ => .blocked "unresolved name required"

theorem throwWrite_eq (n : Nat) (s : Store) :
    Reads s (throwWrite n) (EvalVisibility.throwWrite s n) := by
  unfold throwWrite EvalVisibility.throwWrite
  rw [Reads,effect]
  apply Reads.bind (f := Env.resolve (context "x" true) s.heap strictScope)
  · rw [Reads,isolate_eq,implementation_eq (resolution ..)]
  rintro ⟨result,h⟩
  cases result with
  | normal o =>
    cases o with
    | none =>
      apply Reads.insist
      rw [Reads,sequence,effect]
      exact raised_eq h (num n) s
    | some => rfl
  | _ => rfl

theorem throwWrite_iff :
    Trace (throwWrite n) s (v,h) t ↔ FailedWrite s n v h ∧ t = s :=
  (throwWrite_eq n s).trace.trans (and_congr EvalVisibility.throwWrite_iff Iff.rfl)

theorem write_preserves (hit : Trace (throwWrite n) s (v,h) t) :
    v = num n ∧ t = s ∧ h.extra = s.memory ∧ ∀ i o, s.heap.node i = some o → h.node i = some o := by
  obtain ⟨w,same⟩ := throwWrite_iff.mp hit
  exact ⟨w.value,same,w.unchanged⟩

end JsProof.Test262.EvalVisibilityComposition
