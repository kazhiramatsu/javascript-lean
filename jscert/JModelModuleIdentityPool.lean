import FlowLinear
import Test262ModuleIdentity

/-!
Each namespace key includes the deferred bit. Lookup of an installed
key is read-only. A miss consumes one fresh id and preserves all prior
bindings. The dynamic callback receives the last lookup's identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.NamespacePool
open Test262 Test262.ModuleIdentity
open Flow.Linear (effect machine)
open Flow (Runs)

variable {p : ModuleIdentity.Program} {s t : Pool} {k : Address} {i : Nat} {obs : Observed}

def fetch (k : Address) : Flow.Linear.Code Pool Nat :=
  .read fun s => match s.lookup k with
    | some n => .done n
    | none => .write (s.install k) (.done s.fresh)

theorem fetch_eq (k : Address) (s : Pool) : effect (fetch k) s = some (s.get k) := by
  rw [fetch,effect,Pool.get]
  cases s.lookup k <;> rfl

theorem fetch_iff : Runs machine (fetch k) s i t ↔ s.get k = (i,t) := by
  rw [Flow.Linear.runs_iff,fetch_eq,Option.some.injEq]

theorem extends_pool (h : Runs machine (fetch k) s i t) (valid : Valid s) :
    Valid t ∧ Extends s t ∧ t.lookup k = some i := by
  have kept : Valid (s.get k).2 ∧ Extends s (s.get k).2 ∧
      (s.get k).2.lookup k = some (s.get k).1 :=
    ⟨preserved valid k,retains s k,allocated s k⟩
  rw [fetch_iff.mp h] at kept
  exact kept

def comparisons (bridge eager first second dynamic : Address) : Flow.Linear.Code Pool Observed :=
  (fetch bridge).bind fun via =>
  (fetch eager).bind fun ordinary =>
  (fetch first).bind fun a =>
  (fetch second).bind fun b =>
  (fetch dynamic).bind fun last =>
  .action (finish a b via ordinary last) "namespace import did not settle"

theorem comparisons_eq (bridge eager first second dynamic : Address) (s : Pool) :
    effect (comparisons bridge eager first second dynamic) s =
      ModuleIdentity.run s bridge eager first second dynamic := by
  rw [comparisons]
  repeat' (rw [Flow.Linear.sequence,fetch_eq,Option.bind_eq_bind,Option.bind_some])
  rw [Flow.Linear.action]
  rfl

def actions (p : ModuleIdentity.Program) :=
  comparisons ⟨p.bridge.owner,true⟩ (address p.entry.eager.request)
    (address p.entry.first.request) (address p.entry.second.request) (address p.entry.dynamic.request)

theorem run_iff : Runs machine (actions p) s obs t ↔ p.exec s = some (obs,t) := by
  rw [Flow.Linear.runs_iff,actions,comparisons_eq,Program.exec]

theorem forced_comparisons (linked : shape p) (valid : Valid s)
    (h : Runs machine (actions p) s obs t) :
    Valid t ∧ Extends s t ∧ t.lookup ⟨p.leaf.name,true⟩ = some obs.first ∧
      t.lookup ⟨p.leaf.name,false⟩ = some obs.eager ∧ obs.assertions = [true,true,true,false] := by
  have actual := run_iff.mp h
  obtain ⟨_,b,e,f,g,d⟩ := linked
  rw [Program.exec,b,e,f,g,d] at actual
  obtain ⟨value,post,computed,facts⟩ := reuse valid p.leaf.name
  cases Option.some.inj (actual.symm.trans computed)
  exact facts

def Correct (p : ModuleIdentity.Program) :=
  ∀ s, Valid s → ∃ obs t, Runs machine (actions p) s obs t ∧
    obs.assertions = p.entry.comparisons

theorem agreement_iff (linked : shape p) : Correct p ↔ Agreement p := by
  constructor
  · intro check s valid
    obtain ⟨obs,t,h,compared⟩ := check s valid
    obtain ⟨kept,extends_,deferred,eager,_⟩ := forced_comparisons linked valid h
    exact ⟨obs,t,run_iff.mp h,kept,extends_,deferred,eager,compared⟩
  · intro check s valid
    obtain ⟨obs,t,h,_,_,_,_,compared⟩ := check s valid
    exact ⟨obs,t,run_iff.mpr h,compared⟩

end JsProof.JSCert.Registered.NamespacePool
