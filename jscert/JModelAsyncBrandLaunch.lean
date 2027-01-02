import JModelAsyncBatch
import Test262AsyncRelationBrand

/-!
The first await receives the actual object prepared in the class
store. Establish the three reaction registrations and the exact
pending tasks before any continuation can inspect the private slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.BrandCall
open Test262 AsyncRelationBrand Flow.Linear
open AsyncPrivateCall (finish)

def launchPlan (p : AsyncRelationBrand.Program) : Code AsyncRelationBrand.World Unit :=
  fetch (RelationBrand.install Classes.empty "C" .field "isNameIn" false) fun created =>
  fetch (prepare ⟨created.2,created.1⟩ p.first) fun receiver =>
  fetch (AsyncRelationBrand.start .first receiver.1 {}) fun u =>
  fetch (u.alloc.subscribe 0 (.compare .first 0 u.fresh)) fun v =>
  fetch (v.alloc.subscribe u.fresh (.compare .second u.fresh v.fresh)) fun x =>
  fetch (finish x v.fresh) fun t => .write ⟨{scope := receiver.2},t⟩ (.done ())

theorem launch_eq (p : AsyncRelationBrand.Program) (seed : AsyncRelationBrand.World) :
    effect (launchPlan p) seed = (launch p).map (Prod.mk ()) := by
  rw [launchPlan,Flow.Linear.lookup,launch]
  rcases RelationBrand.install Classes.empty "C" .field "isNameIn" false with _ | ⟨owner,heap⟩
  · rfl
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.lookup]
  rcases prepare ⟨heap,owner⟩ p.first with _ | ⟨i,scope⟩
  · rfl
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.lookup]
  rcases AsyncRelationBrand.start .first i {} with _ | u
  · rfl
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.lookup]
  rcases u.alloc.subscribe 0 (.compare .first 0 u.fresh) with _ | v
  · rfl
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.lookup]
  rcases v.alloc.subscribe u.fresh (.compare .second u.fresh v.fresh) with _ | x
  · rfl
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.lookup]
  cases finish x v.fresh <;> rfl

theorem registered {p : AsyncRelationBrand.Program} {seed s : AsyncRelationBrand.World}
    (openRun : AsyncMachine.Ends (launchPlan p) seed () s) :
    (∃ owner h id,
      RelationBrand.Installed Classes.empty "C" .field "isNameIn" false owner h ∧
      Ready ⟨h,owner⟩ p.first id s.data.scope ∧
      s.tasks.queue = [(.unwrap .first 0,.fulfilled (.object id))]) ∧
    s.tasks.fresh = 5 ∧ s.tasks.lookup 0 = some (.pending [.compare .first 0 2]) ∧
    s.tasks.lookup 2 = some (.pending [.compare .second 2 3]) ∧
    s.tasks.lookup 3 = some (.pending [.report 4]) ∧
    s.data.checks = [] ∧ s.data.reports = [] := by
  have start := trace_iff.mp openRun
  rw [launch_eq] at start
  apply launched (p := p)
  cases eq : launch p with
  | none => rw [eq] at start; cases start
  | some v => rw [eq] at start; cases start; rfl

end JsProof.JSCert.Registered.BrandCall
