import FlowSharing
import FlowResult

/-!
A caller can retain a function value, pass it to other code and invoke it
under a contract indexed by its identity. The precondition is checked against
the heap at each invocation. A returned closure may have no possible witness
in the initial heap, so its creator is responsible for establishing one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

def CallableMeets (m : Module) (cs : Contracts) (id : Nat) (c : Contract) : Prop :=
  ∀ s r args, c.pre s.heap r args →
    wp (guarded m cs) (.send (.invoke id r args)) (c.ensures s r args) s

variable {m : Module} {cs : Contracts} {id : Nat} {s : World}
  {c : Contract} {r : Val} {args : List Val}

theorem Satisfies.callable {fn : Decl} (sat : Satisfies m cs fn c)
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c) :
    CallableMeets m cs id c :=
  fun _ _ _ pre => sat.invoke found listed pre

/-- An arrow retains a lexical receiver. An ordinary function uses the
caller-supplied receiver. The contract observes the attempted call. -/
theorem CallableMeets.closure
    (body : ∀ h r args, c.pre h r args →
      Module.callableAt m id = none ∧ ∃ fn, closureAt h id = some fn ∧
        wp (guarded m cs) (Act.finishCall (execList m fn.body))
          (fun out t => c.post h r args out t.heap) (fn.start args h r)) :
    CallableMeets m cs id c := by
  intro s r args pre
  obtain ⟨fresh,fn,found,out,u,ran,ok⟩ := body s.heap r args pre
  exact ⟨out,{s with heap := u.heap},
    (Runs.guarded_closure fresh found).mpr ⟨u,ran,rfl⟩,ok,rfl,rfl⟩

theorem CallableMeets.correct (h : CallableMeets m cs id c) (pre : c.pre s.heap r args) :
    CorrectCall m cs id s r args c := by
  have w := h s r args pre
  refine ⟨w.executable.1,fun _ _ ran => w.result ran,?_⟩
  intro i recv xs t visit d target
  have allowed : permit m cs (.invoke i recv xs) t := (wp.policy_iff.mp w).2 _ _ visit
  rw [permit,target] at allowed
  exact allowed

theorem CallableMeets.apply {post : Post World Reply} (h : CallableMeets m cs id c)
    (pre : c.pre s.heap r args)
    (next : ∀ out t, c.post s.heap r args out t.heap →
      t.frames = s.frames → t.receiver = s.receiver → post out t) :
    wp (guarded m cs) (.send (.invoke id r args)) post s :=
  (h s r args pre).consequence (fun out t hit => next out t hit.1 hit.2.1 hit.2.2)

end JsProof.Flow
