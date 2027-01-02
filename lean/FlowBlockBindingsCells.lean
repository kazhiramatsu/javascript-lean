import FlowEvalLexicalScope
import FlowLinearIsolate
import Test262BlockBindings

/-!
Reserve the lexical address before installing its first value.
Subsequent writes use the ordinary lexical checks with the active
strictness bit. A failed comparison never emits a comparison event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockBindingsComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open BlockBindings (State Cmd Op Exit Binder Literal restore)
open EvalLexical (select)
variable {s t u : State} {cmd : Cmd} {op : Op} {c : Exit} {x : String} {v : V}
  {p : BlockBindings.Program} {strict : Bool}

def env : Projection EvalLexical.State State :=
  projection State.env (fun s e => {s with env := e})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def memory : Projection LexicalInit.Store State :=
  projection (fun s => s.env.memory) (fun s m => {s with env := {s.env with memory := m}})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def reserve (d : Binder) : Code State Unit := env.lift id (EvalLexicalComposition.reserve d.decl)

theorem reserve_eq (d : Binder) (s : State) : store (reserve d) s = some (s.push d) := by
  rw [reserve,lift_store,EvalLexicalComposition.reserve_eq];rfl

def site (x : String) : Code State Nat :=
  .read fun s => (LexicalInitComposition.resolve (select x s.env.active)).bind fun addr =>
    fetch addr .done

theorem site_eq (x : String) (s : State) :
    effect (site x) s = (s.site x).map fun i => (i,s) := by
  rw [site,effect,sequence,LexicalInitComposition.resolve_eq,State.site]
  cases AsyncNamedScope.get (select x s.env.active) <;> rfl

def load (x : String) : Code State V :=
  .read fun s => (isolate s.env.memory
    (LexicalInitComposition.access s.strict (select x s.env.active) .read)).bind fun
      | (.ok v,_) => .done v
      | _ => .blocked "lexical read failed"

theorem load_eq (x : String) (s : State) :
    effect (load x) s = (s.load x).map fun value => (value,s) := by
  rw [load,effect,sequence,isolate_eq,LexicalInitComposition.access_eq,State.load]
  cases LexicalInit.access s.strict (select x s.env.active) .read s.env.memory with
  | none => rfl
  | some pair => obtain ⟨status,_⟩ := pair; cases status <;> rfl

def init (x : String) (v : V) : Code State Unit :=
  (site x).bind fun i =>
    (memory.lift id (LexicalInitComposition.install i v)).bind fun _ =>
      modify fun t => {t with log := .init x i v :: t.log}

theorem init_eq (x v s) : store (init x v) s = s.init x v := by
  rw [init,store_bind,site_eq,State.init]
  cases s.site x with
  | none => rfl
  | some i =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_then,lift_store,LexicalInitComposition.install_eq]
    dsimp only [memory,projection]
    cases LexicalInit.install i v s.env.memory <;> rfl

def assign (x : String) (v : V) : Code State Unit :=
  .read fun s => (site x).bind fun i =>
    (memory.lift id (LexicalInitComposition.access s.strict
      (select x s.env.active) (.write v))).bind fun
    | .ok _ => modify fun t => {t with log := .write x i v :: t.log}
    | _ => .blocked "lexical write failed"

theorem assign_eq (x v s) : store (assign x v) s = s.store x v := by
  rw [assign,store_read,store_bind,site_eq,State.store]
  cases s.site x with
  | none => rfl
  | some i =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_bind,lift_eq,LexicalInitComposition.access_eq]
    dsimp only [memory,projection]
    cases LexicalInit.access s.strict (select x s.env.active) (.write v) s.env.memory with
    | none => rfl
    | some pair => obtain ⟨status,_⟩ := pair; cases status <;> rfl

def checkValue (x : String) (v : V) : Code State Unit :=
  (site x).bind fun i => (load x).bind fun actual =>
    require (actual = v) (modify fun s => {s with log := .compared x i actual :: s.log})

theorem checkValue_eq (x v s) : store (checkValue x v) s = s.compare x v := by
  rw [checkValue,store_bind,site_eq,State.compare]
  cases s.site x with
  | none => rfl
  | some i =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_bind,load_eq]
    cases s.load x with
    | none => rfl
    | some actual =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [store_require];rfl

theorem compares (checked : Trace (checkValue x v) s () t) :
    ∃ i, Trace (site x) s i s ∧ Trace (load x) s v s ∧ t.env = s.env ∧
      t.log = .compared x i v :: s.log := by
  obtain ⟨i,addr,got,kept,logged⟩ :=
    BlockBindings.compared ((checkValue_eq ..).symm.trans (store_trace.mp checked))
  refine ⟨i,?_,?_,kept,logged⟩
  · rw [Trace,trace_iff,site_eq,addr];rfl
  · rw [Trace,trace_iff,load_eq,got];rfl

end JsProof.Test262.BlockBindingsComposition
