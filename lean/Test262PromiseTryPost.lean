import Test262PromiseTryExec

/-!
Every successful source inspection agrees with constructor and prototype lookup. The saved executor and count increment happen after allocation and before entering the callback. Invalid receivers never allocate a promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
open AsyncPromiseTry (Family)

theorem Checked.expected {s t : State} {ps : List Probe} (run : Checked s ps t) :
    ∀ p ∈ ps, p.receiver.kind = p.expected := by
  induction run with
  | nil => intro p h; cases h
  | cons ok _ _ _ ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | more
    · exact ok
    · exact ih p more

def Correct (k : Family) (p : Inspect) : Prop :=
  k = p.constructor ∧ k.instanceOf p.target = p.positive

def Facts (s : State) : File → Prop
  | .invalid tests =>
    tests.isEmpty = false ∧ (∀ p ∈ tests, p.receiver.kind = p.expected) ∧
      s.world.tasks = AsyncPromiseTry.initial.tasks ∧ s.world.nextPair = 0 ∧
      s.count = 0 ∧ s.saved = none ∧ s.world.trace = []
  | .direct p =>
    Correct .base p ∧ s.world.tasks.lookup 0 = some (.settled Async.unitResult) ∧
      s.trace = [.allocated .base 0,.callback,.returned 0] ∧ s.saved = none ∧ s.count = 0
  | .counted p c =>
    Correct .sub p ∧ s.world.tasks.lookup 0 = some (.settled Async.unitResult) ∧
      s.trace = [.allocated .sub 0,.saved ⟨AsyncPromiseTry.initial.fresh⟩,.increment 1,
        .callback,.returned 0] ∧ s.saved = some ⟨AsyncPromiseTry.initial.fresh⟩ ∧ s.count = 1 ∧
      c.count = 1 ∧ c.kind = typeOf s.saved

theorem File.Execution.facts {f : File} {s : State} (run : f.Execution s) : Facts s f := by
  cases run with
  | invalid nonempty checked =>
    obtain ⟨tasks,pair,count,saved,trace⟩ := checked.untouched
    exact ⟨nonempty,checked.expected,tasks,pair,count,saved,trace⟩
  | direct built checks =>
    have yes := checks.accepted
    rw [built.output.2.1] at yes
    obtain ⟨tasks,trace,saved,count⟩ := checks.retains
    obtain ⟨ordered,capture,n⟩ := built.direct
    refine ⟨(inspect_iff _ _).mp yes,?_,trace.trans ordered,saved.trans capture,count.trans n⟩
    rw [tasks]
    exact (built.immediate rfl rfl).1
  | @counted p c b _ valid built checks =>
    have yes := checks.accepted
    rw [built.output.2.1,List.all_append] at yes
    obtain ⟨shape,fields⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨tasks,trace,saved,count⟩ := checks.retains
    obtain ⟨ordered,capture,n,_⟩ := built.derived (by decide)
    have small : b.state.count = 1 := n
    obtain ⟨observed,kind⟩ := (counter_iff _ _ (by rw [small]; decide) valid).mp fields
    refine ⟨(inspect_iff _ _).mp shape,?_,trace.trans ordered,saved.trans capture,count.trans n,
      observed.symm.trans small,?_⟩
    · rw [tasks]
      exact (built.immediate rfl rfl).1
    · rw [saved,kind]

def File.Post (f : File) (last : State) : Prop := Facts last f ∧ last.Normal

theorem File.Success.post {f : File} {last : State} (ok : f.Success last) : f.Post last :=
  ⟨ok.1.facts,ok.2⟩

end JsProof.Test262.PromiseTry
