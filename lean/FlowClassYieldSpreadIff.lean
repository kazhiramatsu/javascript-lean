import Test262YieldSpread

/-! Completeness of the original source judgment. In particular an
    assertion of inequality, a dense array equality and the absence
    of a private name have constructive executable witnesses. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)

theorem permitted {b : Bool} (ok : b = true) :
    (guard b : Option Unit) = some () := by rw [ok]; rfl

theorem same {x y : V} {expected : Bool} (eq : x = y ↔ expected = true) :
    (Properties.same x y == expected) = true := by
  rw [← Properties.same_iff] at eq
  cases found : Properties.same x y <;> cases expected <;> rw [found] at eq
  · rfl
  · cases eq.mpr rfl
  · cases eq.mp rfl
  · rfl

theorem absent {s p i} (ok : Absent s p i) : p.check s = some (.absent i p.key) := by
  obtain ⟨hidden,o,path,atKey,obj,missing⟩ := ok
  unfold Probe.check Binding.probe
  rw [path]
  dsimp only
  rw [atKey]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [obj]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [missing]
  rfl

theorem verified_iff {s} {t : Test} {e} : t.check s = some e ↔ Verified s t e := by
  refine ⟨verified,?_⟩
  intro got
  cases got with
  | same left right eq =>
    rw [Test.check]
    exact repack left (repack right (repack (permitted (same eq)) rfl))
  | array read hit =>
    rw [Test.check]
    exact repack read (repack (permitted hit) rfl)
  | compare a b x y =>
    rw [Test.check]
    exact repack a (repack b (repack x (repack y
      (repack (permitted (compare_iff.mpr rfl)) rfl))))
  | absent found => exact absent found

theorem pre_iff {s ps es} : pre s ps = some es ↔ CheckedBefore s ps es := by
  refine ⟨checked_before,?_⟩
  intro proved
  induction proved with
  | done => rfl
  | more ok _ ih =>
    rw [pre]
    exact repack (verified_iff.mpr ok) (repack ih rfl)

theorem launch_iff {s t : State} : s.launch = some t ↔ Launched s t := by
  refine ⟨launched,?_⟩
  rintro ⟨selected,result,_⟩
  rw [State.launch,selected]
  exact congrArg some result.symm

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  refine ⟨step_sound,?_⟩
  intro ran
  cases ran with
  | next input tick keep =>
    rw [step]
    exact repack input (repack (tick_iff.mpr tick) (repack keep rfl))
  | alias read write =>
    rw [step]
    exact repack read (repack write rfl)
  | test ok =>
    rw [step]
    exact repack (verified_iff.mpr ok) rfl

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  refine ⟨execute_sound,?_⟩
  intro ran
  induction ran with
  | done => rfl
  | more head _ ih =>
    rw [execute]
    exact repack (step_iff.mpr head) (repack ih rfl)

theorem run_iff {p : Program} {out} : p.run = some out ↔ Evaluated p out := by
  refine ⟨run_sound,?_⟩
  rintro ⟨ready,before,started,events,t,prepared,observed,go,ran,reached,seen,rfl⟩
  have final : (t.status.reached && events.any Event.assertion) = true := by rw [reached,seen]; rfl
  rw [Program.run]
  exact repack prepared (repack (pre_iff.mpr observed) (repack (launch_iff.mpr go)
    (repack (execute_iff.mpr ran) (repack (permitted final) rfl))))

end JsProof.Test262.YieldSpread.YieldFlow
