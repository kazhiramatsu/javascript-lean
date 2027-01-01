import FlowClassFactoryProduce

/-! Two invocations of one builder allocate ordered owners, including
    when both evaluations run in the same realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

variable {p : Factory.Program} {w t : World} {first second : ObjectId}

def prepare (p : Factory.Program) : Task (ObjectId × ObjectId) :=
  (produce p.factory p.first).bind fun first =>
  (produce p.factory p.second).bind fun second =>
  .done (first,second)

theorem pair_iff :
    Runs machine (prepare p) {} (first,second) w ↔
      ∃ middle, Produced {} p.factory p.first first middle ∧
        Produced middle p.factory p.second second w := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨_,middle,a,more⟩
    obtain ⟨_,_,b,last⟩ := Runs.bind_iff.mp more
    cases last
    exact ⟨middle,produce_iff.mp a,produce_iff.mp b⟩
  · rintro ⟨middle,a,b⟩
    exact ⟨_,_,produce_iff.mpr a,Runs.bind_iff.mpr ⟨_,_,produce_iff.mpr b,.done⟩⟩

theorem distinct (ran : Runs machine (prepare p) {} (first,second) w) :
    first < second ∧ lookup first w.origins = some p.first.domain ∧
      lookup second w.origins = some p.second.domain := by
  obtain ⟨middle,a,b⟩ := pair_iff.mp ran
  have lt : first < second := b.1.symm ▸ a.2.1
  refine ⟨lt,?_,?_⟩
  · rw [b.2.2.1,a.2.2.1,lookup,ite_eq_right (Nat.ne_of_lt lt),lookup,ite_eq_left rfl]
  · rw [b.2.2.1,lookup,ite_eq_left rfl]

theorem ready_iff :
    (∃ pair, Runs machine (prepare p) {} pair w) ↔ p.Ready w := by
  constructor
  · rintro ⟨⟨first,second⟩,ran⟩
    obtain ⟨_,a,b⟩ := pair_iff.mp ran
    exact ⟨_,_,_,a,b,distinct ran⟩
  · rintro ⟨first,middle,second,a,b,_⟩
    exact ⟨_,pair_iff.mpr ⟨middle,a,b⟩⟩

end JsProof.Test262.Classes.FactoryFlow
