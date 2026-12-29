import Test262ModuleMissingSyntax
import Test262ModuleMissingLoad
import Test262ModuleFailureJobs

/-!
Positive async module whose dynamic import rejects during dependency
loading. The host must establish the missing input independently.
The proof excludes any successful link, including one permitting a
deferred dependency to be skipped during loading.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleMissing
open Modules (File)
open ModuleDeferredGraph (Edge)

def Program.db (p : Program) : Modules.Table :=
  let ns := Edge.deferred p.guarded.target p.guarded.binding
  [(p.name,.valid (Modules.record [])),
   (p.main,.valid (Modules.record ns.items)),
   (p.target,.valid (Modules.record (Edge.eager p.request).items))]

def Program.closed (p : Program) : Prop :=
  p.root.request = p.main ∧ p.guarded.target = p.target ∧
  p.root.field = p.guarded.field ∧ p.root.assertion = p.root.field

instance (p) : Decidable (Program.closed p) := by
  unfold Program.closed
  infer_instance

def check (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  return ModuleSourceBinding.unique files && decide p.closed &&
    decide (Modules.link p.db p.name = some .ready) &&
    decide (absent p.db (Modules.loadBudget p.db) [] [p.main] = some p.request)

structure Verified (files : List File) (p : Program) : Prop where
  parsed : Read.Reads files p
  distinct : ModuleSourceBinding.unique files = true
  requests : p.closed
  linked : Modules.Links p.db p.name .ready
  route : Missing p.db [] [p.main] p.request
  missing : Modules.findSource p.request p.db = none
  noLink : ∀ status, ¬ Modules.Links p.db p.main status
  noEffects : ∀ {σ α : Type} id (body : σ → Except Nat α × σ) s,
    enter p.db p.main id body s = some (.error id,s)
  caught : ∀ id, (ModuleFailure.Jobs.missing id).map
    (fun r => (r.1,ModuleFailure.Jobs.finish r.2)) = some (id,true)

def Pass (files : List File) := ∃ p, Verified files p

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  simp only [Id.run,pure] at ok
  split at ok
  next p parsed =>
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨distinct,inputs⟩,ready⟩,miss⟩ := ok
    have m := witness miss
    exact ⟨p,Read.decoded parsed,distinct,inputs,Modules.link_sound ready,m,m.lookup,m.noLink,
      fun id f s => unchanged miss id f s,ModuleFailure.Jobs.missing_identity⟩
  · contradiction

def run (p : Program) (id : Nat) : Option (Bool × Bool) := do
  let (.error reason,flag) ← enter p.db p.main id (fun _ => (.ok (),true)) false | none
  let (_,jobs) ← ModuleFailure.Jobs.missing reason
  return (flag,ModuleFailure.Jobs.finish jobs)

theorem Verified.returns {p files} (h : Verified files p) (id : Nat) :
    run p id = some (false,true) := by
  unfold run
  rw [h.noEffects]
  exact congrArg (Option.map (fun r : Nat × Bool => (false,r.2))) (h.caught id)

end JsProof.Test262.ModuleMissing
