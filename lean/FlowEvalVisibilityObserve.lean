import FlowEvalVisibilityCompare

/-!
Post-eval observations use the restored caller environment. A strict
write produces its exceptional heap, while the two-scope typeof comparison
returns the updated script heap. The projection retains both outcomes.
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


open EvalVisibility (nestOwner)

def ifAbsent (x : String) (chain : Scope) (k : Code Store Heap) :=
  (absent chain x).bind fun free => insist free k

theorem ifAbsent_eq {k : Code Store Heap} {f : Option Heap} (seen : Reads s k f) :
    Reads s (ifAbsent x chain k) (do guard (EvalCells.absent s chain x);f) := by
  rw [Reads,ifAbsent,sequence,absent_eq]
  exact Reads.insist seen

def observe (p : Scenario) (caller : Bool) : Code Store Heap :=
  let x := p.body.name
  match p.test with
  | .compareTypes a b => compare p.call.direct x a b
  | .privateFn expected =>
    ifAbsent x inside (expect (typeOf inside x localFrame) (.primitive (.text expected)) heap)
  | .nestedVar _ expected _ =>
    expect (readValue nested (nestOwner (p.strict caller)) x) (num expected) heap
  | .globalVar _ expected => expect (readValue inside root x) (num expected) heap
  | .strictWrite n =>
    insist caller ((throwWrite n).bind fun result =>
      require (result.1 = num n) (.done result.2))
  | .distinct _ expected finalValue =>
    expect (readValue inside localFrame x) (num expected) <|
      expect (readValue top root x) (num finalValue) heap
  | .noLeak => ifAbsent x top heap

theorem observe_eq (p : Scenario) (caller : Bool) (s : Store) :
    Observes s (observe p caller) (EvalVisibility.observe p caller s) := by
  unfold observe EvalVisibility.observe
  cases p.test with
  | compareTypes => exact compare_eq ..
  | privateFn =>
    apply Reads.observes
    apply ifAbsent_eq
    apply expect_eq (typeOf_eq ..)
    rfl
  | nestedVar | globalVar =>
    apply Reads.observes
    apply expect_eq (readValue_eq ..)
    rfl
  | distinct =>
    apply Reads.observes
    apply expect_eq (readValue_eq ..)
    apply expect_eq (readValue_eq ..)
    rfl
  | noLeak => exact (ifAbsent_eq (by rfl)).observes
  | strictWrite n =>
    apply Reads.observes
    apply Reads.insist
    apply Reads.bind (throwWrite_eq ..)
    rintro ⟨v,h⟩
    rw [Reads,require_eq]
    dsimp only
    cases (guard (v = num n) : Option Unit) <;> rfl

theorem observe_iff :
    (∃ z, Trace (observe p caller) s h z) ↔ EvalVisibility.observe p caller s = some h :=
  (exists_congr fun _ => Flow.VM.execution_iff).trans (observe_eq p caller s).exists_run

theorem strict_error (selected : p.test = .strictWrite n) (hit : Trace (observe p caller) s h t) :
    caller = true ∧ Trace (throwWrite n) s (num n,h) s ∧ h.extra = s.memory := by
  obtain ⟨on,failed⟩ := EvalVisibility.strict_error selected (observe_iff.mp ⟨t,hit⟩)
  exact ⟨on,throwWrite_iff.mpr ⟨failed,rfl⟩,failed.unchanged.1⟩

theorem split_read {before inner finalValue}
    (selected : p.test = .distinct before inner finalValue)
    (hit : Trace (observe p caller) s h t) :
    Trace (readValue inside localFrame p.body.name) s (num inner) s ∧
    Trace (readValue top root p.body.name) s (num finalValue) s := by
  obtain ⟨a,b⟩ := EvalVisibility.split_read selected (observe_iff.mp ⟨t,hit⟩)
  exact ⟨EvalCellsComposition.readValue_iff.mpr ⟨a,rfl⟩,
    EvalCellsComposition.readValue_iff.mpr ⟨b,rfl⟩⟩

end JsProof.Test262.EvalVisibilityComposition
