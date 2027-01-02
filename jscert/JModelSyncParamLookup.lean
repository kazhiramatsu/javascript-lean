import JModelSyncParamEntry

/-!
Direct reads walk the body chain, while closure calls walk the saved
chain. The same binding name can resolve to two different cells. Lookup
is a read-only operation in both cases and preserves the global slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ParamEval
open Test262 Test262.SyncEvalParams
open Test262.AsyncEvalParams.Inner (Declaration)
open Flow (Runs)
open Flow.Linear (Code machine require require_iff fetch)
variable {s t u : SyncEvalParams.Store} {target : Target} {d : Declaration} {g : Global}
  {a : SyncEvalParams.Arrow} {b : SyncEvalParams.Block} {p : SyncEvalParams.Program}
  {e : Entry} {r : Receipt}

variable {chain : Chain} {v : Cell}

def resolve : Chain → Code SyncEvalParams.Store Cell
  | [] => .blocked "no cell on this scope chain"
  | region :: rest => .read fun live =>
    match live.slot region with
    | some value => .done value
    | none => resolve rest

theorem resolve_iff :
    Runs machine (resolve chain) s v t ↔ s.read chain = some v ∧ s = t := by
  induction chain with
  | nil => exact ⟨(fun h => by cases h),fun h => nomatch h.1⟩
  | cons region rest ih =>
    rw [resolve,Runs.read_iff,SyncEvalParams.Store.read]
    cases s.slot region with
    | none => exact ih
    | some val =>
      change Runs machine (.done val) s v t ↔ some val = some v ∧ s = t
      rw [Runs.done_iff]
      exact and_congr_left fun _ => ⟨congrArg some,Option.some.inj⟩

theorem found :
    Runs machine (resolve chain) s v s ↔ Found s chain v := by
  rw [resolve_iff,and_iff_left rfl,found_iff]

def callSaved : Code SyncEvalParams.Store Cell :=
  .read fun live => fetch live.saved resolve

theorem saved_iff :
    Runs machine callSaved s v t ↔ s.invoke = some v ∧ s = t := by
  rw [callSaved,Runs.read_iff,SyncEvalParams.Store.invoke]
  cases s.saved with
  | none => exact ⟨(fun h => by cases h),fun h => nomatch h.1⟩
  | some stack => exact resolve_iff

theorem dual (g : Global) (value : Cell) (binding : Binding) :
    let live := (scope g value true).enter binding
    Runs machine (resolve bodyChain) live (binding.shadows value) live ∧
    Runs machine callSaved live value live ∧ live.global = g := by
  obtain ⟨body,closure,slot⟩ := body_lookup g value true binding
  exact ⟨resolve_iff.mpr ⟨body,rfl⟩,saved_iff.mpr ⟨closure,rfl⟩,slot⟩

theorem shadowed (g : Global) (left right : Values.Text) (ne : left ≠ right) :
    let live := (scope g (.text left) true).enter (.lexical right)
    Runs machine (resolve bodyChain) live (.text right) live ∧
    Runs machine callSaved live (.text left) live ∧
    ¬ Runs machine callSaved live (.text right) live := by
  obtain ⟨body,called,_⟩ := dual g (.text left) (.lexical right)
  refine ⟨body,called,?_⟩
  intro wrong
  exact ne (Cell.text.inj (Option.some.inj ((saved_iff.mp called).1.symm.trans (saved_iff.mp wrong).1)))

end JsProof.JSCert.Registered.ParamEval
