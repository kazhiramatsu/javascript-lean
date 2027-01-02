import FlowAnnexEvalCells
import Test262ParameterScopeEnvironment

/-!
The first present name wins, even if its binding is uninitialized.
A separate slot read controls access and assignment, so an inaccessible
binding can never redirect an update to a different environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ParameterScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region Closure Chain globals parameters variables)
open Values (Datum)
variable {s t : Store} {name : String} {env : Chain} {r : Region} {v : Datum}

def put (region : Region) (x : String) (cell : Option Cell) : Code Store Unit :=
  .read fun st => .write (st.put region x cell) (.done ())

theorem put_eq (r : Region) (name : String) (cell : Option Cell) (s : Store) :
    store (put r name cell) s = some (s.put r name cell) := rfl

def resolve (x : String) : Chain → Code Store Region
  | [] => .blocked "unbound name"
  | scope :: outer => .read fun st =>
    if (st.slot scope x).isSome then .done scope else resolve x outer

theorem resolve_eq (x : String) (chain : Chain) (s : Store) :
    effect (resolve x chain) s = (s.resolve x chain).map fun scope => (scope,s) := by
  induction chain with
  | nil => rfl
  | cons scope outer ih =>
    rw [resolve,effect,Store.resolve]
    cases (s.slot scope x).isSome with
    | false => exact ih
    | true => rfl

theorem on_store {A S : Type} {x : Code S A} {s t : S} {v : A} {out : Option A}
    (eq : effect x s = out.map fun a => (a,s)) :
    Trace x s v t ↔ out = some v ∧ s = t := by
  rw [Trace,trace_iff,eq]
  cases out with
  | none => constructor <;> intro h <;> cases h <;> contradiction
  | some => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

theorem resolve_iff : Trace (resolve name env) s r t ↔
    ParameterScope.Resolves s name env r ∧ s = t :=
  (on_store (resolve_eq ..)).trans (and_congr ParameterScope.resolve_iff Iff.rfl)

def read (x : String) (chain : Chain) : Code Store Cell :=
  (resolve x chain).bind fun scope => .read fun st =>
    fetch (st.slot scope x) fun slot => fetch slot .done

theorem read_eq (x : String) (chain : Chain) (s : Store) :
    effect (read x chain) s = (s.read x chain).map fun cell => (cell,s) := by
  rw [read,sequence,resolve_eq,Store.read]
  cases s.resolve x chain with
  | none => rfl
  | some scope =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [effect]
    cases s.slot scope x with
    | none => rfl
    | some a => cases a <;> rfl

theorem read_iff {v : Cell} : Trace (read name env) s v t ↔
    (∃ scope, ParameterScope.Resolves s name env scope ∧
      s.slot scope name = some (some v)) ∧ s = t :=
  (on_store (read_eq ..)).trans (and_congr ParameterScope.read_iff Iff.rfl)

def assign (x : String) (chain : Chain) (value : Cell) : Code Store Unit :=
  (resolve x chain).bind fun scope => .read fun st =>
    fetch (st.slot scope x) fun slot => fetch slot fun _ => put scope x (some value)

theorem assign_eq (x : String) (chain : Chain) (value : Cell) (s : Store) :
    store (assign x chain value) s = s.assign x chain value := by
  rw [assign,store_bind,resolve_eq,Store.assign]
  cases s.resolve x chain with
  | none => rfl
  | some scope =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_read]
    cases s.slot scope x with
    | none => rfl
    | some a => cases a <;> rfl

theorem shadow {outer : Chain} {value : Cell} (hidden : s.slot r name = some none) :
    effect (read name (r::outer)) s = none ∧
      store (assign name (r::outer) value) s = none := by
  rw [read_eq,assign_eq,Store.read,Store.assign,Store.resolve,hidden]
  dsimp only [Option.isSome]
  rw [ite_eq_left rfl]
  dsimp only [Bind.bind,Option.bind]
  rw [hidden]; exact ⟨rfl,rfl⟩

end JsProof.Test262.ParameterScopeComposition
