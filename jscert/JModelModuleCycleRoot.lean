import JModelModuleCycleVisit

/-!
An evaluated component either reuses its root capability or installs
one before resolving it. Reading a successful member directly can give
the wrong outcome. The redirect to its actual root is indispensable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleRoot
open Test262 Test262.DynamicCycle
open CycleVisit (Store)
open Flow (Runs)
open Flow.Linear (machine effect fetch)
variable {s t : Store} {e : Edition} {id : Nat} {v root : Vertex}

def attach (root : Vertex) : CycleJob.Code Nat :=
  .read fun s =>
    let c := s.cell root
    if c.status = .done then
      match c.capability with
      | some i => .done i
      | none =>
        let i := s.tasks.fresh
        .write (s.put root {c with capability := some i})
          (.read fun t => fetch (t.tasks.alloc.settle i (answer c))
            fun q => .write {t with tasks := q} (.done i))
    else .blocked "unfinished component"

theorem attach_eq (root : Vertex) (s : Store) :
    effect (attach root) s = evaluateRoot s root := by
  rw [attach,effect,evaluateRoot]
  dsimp only
  unfold guard
  by_cases done : (s.cell root).status = .done
  · rw [ite_eq_left done,ite_eq_left done]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases (s.cell root).capability with
    | some i => rfl
    | none =>
      dsimp only [effect]
      rw [Flow.Linear.lookup]
      rfl
  · rw [ite_eq_right done,ite_eq_right done]
    rfl

def resume (e : Edition) (v : Vertex) : CycleJob.Code Nat :=
  .read fun s => fetch (redirect e s v) attach

theorem resume_iff :
    Runs machine (resume e v) s id t ↔ evaluate e s v = some (id,t) := by
  rw [Flow.Linear.runs_iff,resume,effect,Flow.Linear.lookup,evaluate]
  cases redirect e s v with
  | none => rfl
  | some root =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [attach_eq]

theorem cached_root (done : (s.cell v).status = .done) (eq : (s.cell v).root = some root)
    (finished : (s.cell root).status = .done) (known : (s.cell root).capability = some id) :
    Runs machine (resume e v) s id s := by
  rw [resume_iff,evaluate,has_root done eq]
  exact cached finished known

theorem fresh_root (done : (s.cell v).status = .done) (eq : (s.cell v).root = some root)
    (finished : (s.cell root).status = .done) (new : (s.cell root).capability = none) :
    ∃ u, Runs machine (resume e v) s s.tasks.fresh u ∧
      (u.cell root).capability = some s.tasks.fresh ∧
      (u.cell root).failure = (s.cell root).failure ∧
      u.tasks.lookup s.tasks.fresh = some (.settled (answer (s.cell root))) ∧
      (∀ i, i < s.tasks.fresh → u.tasks.lookup i = s.tasks.lookup i) ∧
      ∀ w, w ≠ root → u.cell w = s.cell w := by
  obtain ⟨u,ran,h⟩ := installs finished new
  refine ⟨u,?_,h⟩
  rw [resume_iff,evaluate,has_root done eq]
  exact ran

theorem bypassed (e : Edition) (i : Nat) :
    Runs machine (resume e .c) (added i) 9 (replayed i) ∧
    ∃ t, Runs machine (attach .c) (added i) 9 t ∧
      t.tasks.lookup 9 = some (.settled ModuleDynamic.returned) ∧
      (replayed i).tasks.lookup 9 ≠ t.tasks.lookup 9 := by
  obtain ⟨t,bad,diff⟩ := bypass i
  exact ⟨resume_iff.mpr (reentered e i).fresh,t,
    Flow.Linear.runs_iff.mpr ((attach_eq _ _).trans bad),diff⟩

end JsProof.JSCert.Registered.CycleRoot
