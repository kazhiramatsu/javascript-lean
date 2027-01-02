import FlowEvalCellsMemory

/-!
Resolve through all lexical and object records and verify the owner.
A successful read returns the value without a heap change. A failed
lookup is distinguished from an unresolved reference.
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


open AnnexConflictComposition (resolve resolution)

def claim (c : Env.Context Memory) (chain : Scope) (r : Env.Record) : Code Heap Unit :=
  (resolve c chain).bind fun
    | .normal (some a) => require (a = r) (.done ())
    | _ => .blocked "reference not resolved"

theorem claim_eq (c : Env.Context Memory) (chain : Scope) (r : Env.Record) (h : Heap) :
    store (claim c chain r) h = WithEval.claim c chain r h := by
  rw [claim,store_bind,implementation_eq (resolution ..),WithEval.claim]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out with
  | normal candidate =>
    cases candidate with
    | some a => exact store_require ..
    | none => rfl
  | _ => rfl

theorem claim_iff {c} {out : Heap} :
    Trace (claim c chain r) h () out ↔ Env.Resolves c h chain (.normal (some r),out) := by
  rw [Trace,store_trace,claim_eq,WithEval.claim_iff]

def takeValue (c : Env.Context Memory) (chain : Scope) (r : Env.Record) : Code Heap V :=
  (claim c chain r).bind fun _ =>
    (Flow.ObjectEffect.lift (fun h => Env.read c h (some r))).bind fun
      | .normal (_,v) => .done v
      | _ => .blocked "exception on read"

theorem takeValue_eq (c : Env.Context Memory) (chain : Scope) (r : Env.Record) (h : Heap) :
    effect (takeValue c chain r) h = WithEval.fetch c chain r h := by
  rw [takeValue,sequence,store_effect,claim_eq,WithEval.fetch]
  cases WithEval.claim c chain r h with
  | none => rfl
  | some u =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [sequence,implementation_eq (Flow.ObjectEffect.atomic _)]
    apply continue_eq
    rintro ⟨v,t⟩
    cases v <;> rfl

def readValue (chain : Scope) (r : Env.Record) (x : String) : Code Store V :=
  .read fun s => (isolate s.heap (takeValue (context x) chain r)).bind fun result =>
    insist (EvalCells.sameHeap result.2 s.heap) (.done result.1)

theorem readValue_eq (chain : Scope) (r : Env.Record) (x : String) (s : Store) :
    effect (readValue chain r x) s = (EvalCells.readValue s chain r x).map fun v => (v,s) := by
  rw [readValue,effect,sequence,isolate_eq,takeValue_eq,EvalCells.readValue]
  cases WithEval.fetch (context x) chain r s.heap with
  | none => rfl
  | some p =>
    obtain ⟨w,t⟩ := p
    dsimp only [Option.map,Bind.bind,Option.bind]
    cases EvalCells.sameHeap t s.heap <;> rfl

theorem readValue_iff :
    Trace (readValue chain r x) s v t ↔ EvalCells.readValue s chain r x = some v ∧ s = t := by
  rw [Trace,trace_iff,readValue_eq]
  cases EvalCells.readValue s chain r x with
  | none => exact ⟨(fun bad => nomatch bad), fun ⟨bad,_⟩ => nomatch bad⟩
  | some a =>
    constructor
    · intro hit;cases hit;exact ⟨rfl,rfl⟩
    · rintro ⟨hit,rfl⟩;cases hit;rfl

theorem resolved (run : Trace (readValue chain r x) s v t) :
    t = s ∧ ∃ u, Trace (claim (context x) chain r) s.heap () u ∧
      Env.read (context x) u (some r) = some (.normal (r,v),t.heap) := by
  obtain ⟨hit,rfl⟩ := readValue_iff.mp run
  obtain ⟨u,found,last⟩ := EvalCells.read_iff_value.mp hit
  exact ⟨rfl,_,claim_iff.mpr found,last⟩

def absent (chain : Scope) (x : String) : Code Store Bool :=
  .read fun s => (snapshot s.heap (resolve (context x) chain)).bind fun
    | some (.normal none,t) => .done (EvalCells.sameHeap t s.heap)
    | _ => .done false

theorem absent_eq (chain : Scope) (x : String) (s : Store) :
    effect (absent chain x) s = some (EvalCells.absent s chain x,s) := by
  rw [absent,effect,sequence,snapshot_eq,implementation_eq (resolution ..),EvalCells.absent]
  cases Env.resolve (context x) s.heap chain with
  | none => rfl
  | some result =>
    obtain ⟨out,t⟩ := result
    cases out with
    | normal b => cases b <;> rfl
    | _ => rfl

end JsProof.Test262.EvalCellsComposition
