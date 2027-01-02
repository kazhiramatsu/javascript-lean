import JModelForInRegion

/-!
The Script's single visible property is enumerated normally. The
final observation requires both an actual early return and its numeric
result, including the post-increment count seen by the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInReturnFile
open Test262 Test262.ForInReturn
open Test262.ForOf (Counters)
open ForInCarry (Reached)
open ForInRegion (execute)

def Execution (p : ForInReturn.Program) (r : Outcome Counters) :=
  Reached (execute (region (.num p.value) p.place)) [] 1 .undef
    (initial p.data) (Objects.ForIn.start 0) r

theorem execution_iff {p : ForInReturn.Program} {r} : Execution p r ↔ p.execute = some r :=
  ForInCarry.reached_iff (ForInRegion.models _ _)

def Evidence (p : ForInReturn.Program) := ∃ r, Execution p r ∧ p.valid r = true

theorem stopped {p : ForInReturn.Program} {r} (ran : Execution p r) :
    r.keys = [name] ∧ r.exit = .leave (.num p.value) ∧
    r.heap = after p.place (initial p.data) name ∧ r.heap.extra.i = 1 := by
  have eq := (execution_iff.mp ran).symm.trans p.ran
  cases Option.some.inj eq
  exact ⟨rfl,rfl,rfl,(post p.place (initial p.data) name).2.2⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    ForInReturn.Pass strict src ↔
      Accepted sys s AsyncFromSync.lexAll ForInReturn.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,r,l,m,a,b⟩ => ⟨ts,p,l,m,r,execution_iff.mpr a,b⟩,
    fun ⟨ts,p,l,m,r,a,b⟩ => ⟨ts,p,r,l,m,execution_iff.mp a,b⟩⟩

end JsProof.JSCert.Registered.ForInReturnFile
