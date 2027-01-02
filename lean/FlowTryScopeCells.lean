import FlowParameterScopeClosure
import FlowSeries
import Test262TryScopeCells

/-!
A declaration fills one uninitialized slot in the current frame.
Assignment and closure capture each resolve their own target first.
Lists of effects split at any command and share the exact boundary store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Region Chain globals parameters variables)
open ParameterScopeComposition (put put_eq assign assign_eq save save_eq)
open Values (Datum Text)
open TryScope (Effect)
variable {s t : Store} {env : Chain} {a : Effect} {as bs : List Effect}

def update (env : Chain) : Effect → Code Store Unit
  | .initX v =>
    match env with
    | [] => .blocked "no current frame"
    | frame :: _ => .read fun s =>
      match s.slot frame "x" with
      | some none => put frame "x" (some (.value v))
      | _ => .blocked "expected a lexical declaration"
  | .assign v => assign "x" env (.value v)
  | .capture name => save ⟨name,"x"⟩ env

theorem update_eq (env : Chain) (a : Effect) (s : Store) :
    store (update env a) s = Effect.update env s a := by
  cases a with
  | initX x =>
    cases env with
    | nil => rfl
    | cons frame rest =>
      rw [update,store_read,Effect.update]
      cases s.slot frame "x" with
      | none => rfl
      | some a => cases a <;> rfl
  | assign => exact assign_eq ..
  | capture => exact save_eq ..

theorem update_iff : Trace (update env a) s () t ↔ TryScope.Changed env s a t := by
  rw [Trace,store_trace,update_eq,TryScope.update_iff]

def effects (env : Chain) := Flow.Series.compile (update env)

theorem effects_eq (env : Chain) (as : List Effect) (s : Store) :
    store (effects env as) s = TryScope.applyAll env as s := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    unfold effects at *
    rw [Flow.Series.compile,TryScope.applyAll]
    exact store_after (update_eq ..) ih

theorem effects_iff : Trace (effects env as) s () t ↔ TryScope.Effects env as s t := by
  rw [Trace,store_trace,effects_eq,TryScope.apply_iff]

theorem append : Trace (effects env (as ++ bs)) s () t ↔
    ∃ u, Trace (effects env as) s () u ∧ Trace (effects env bs) u () t :=
  Flow.Series.trace_append

end JsProof.Test262.TryScopeComposition
