import JModelAsiMachine

/-!
Induction on the relational proof supplies all machine entries, including
the actual executions of nested loop bodies. The supplied body action
need only be sound where it returns.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiMachine
open Test262 Test262.Asi
open Values (Datum)
open Flow (Plan)

variable {s t u : Asi.Scope} {p : Asi.Stmt} {c : Asi.Completion}
  {g : Body} {v : Datum} {b : Bool} {q : Head}

variable {fn : Asi.Action} {step : Asi.Turn}

theorem turn_eq (g : Body) (fn : Asi.Action) (b : Bool) (v : Datum) (s : Asi.Scope) :
    (g.instance fn).turn b v s = (do
      let (go,u) ← test ⟨g,b,v⟩ s
      if !go then return (.done (Asi.normal v),u)
      let (r,z) ← fn u
      Asi.advance g.name g.increment v r z) := by
  cases b <;> rfl

theorem turn_runs
    (body : ∀ i r j, fn i = some (r,j) → Flow.Runs machine (compile g.stmt) i r j)
    (ok : (g.instance fn).turn b v s = some (step,t)) :
    Flow.Runs machine (turn ⟨g,b,v⟩) s step t := by
  rw [turn_eq] at ok
  obtain ⟨⟨go,u⟩,tested,next⟩ := Objects.Assign.bind_some_iff.mp ok
  refine Flow.Runs.bind_iff.mpr ⟨go,u,atom.mpr tested,?_⟩
  cases go with
  | false =>
    cases next
    exact .done
  | true =>
    obtain ⟨⟨d,z⟩,ran,last⟩ := Objects.Assign.bind_some_iff.mp next
    exact Flow.Runs.bind_iff.mpr ⟨d,z,body _ _ _ ran,atom.mpr last⟩

theorem loops_run
    (body : ∀ i r j, fn i = some (r,j) → Flow.Runs machine (compile g.stmt) i r j)
    (ok : Loops (g.instance fn) b v s c t) :
    Flow.Runs machine (g.enter b v) s c t := by
  induction ok with
  | done stop =>
    exact request.mpr (Flow.Runs.bind_iff.mpr ⟨_,_,turn_runs body stop,.done⟩)
  | more next _ ih =>
    exact request.mpr (Flow.Runs.bind_iff.mpr ⟨_,_,turn_runs body next,ih⟩)

theorem runs (ok : Asi.Runs p s c t) : Flow.Runs machine (compile p) s c t := by
  induction ok with
  | @simple stmt _ _ _ hit =>
    cases stmt <;> first | exact atom.mpr hit | cases hit
  | abrupt _ bad first =>
    rw [compile,sequence]
    refine Flow.Runs.bind_iff.mpr ⟨_,_,first,?_⟩
    rw [ite_eq_left bad]
    exact .done
  | sequence _ normal _ left right =>
    rw [compile,sequence]
    refine Flow.Runs.bind_iff.mpr ⟨_,_,left,?_⟩
    rw [ite_eq_right (not_not_intro normal)]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,right,.done⟩
  | @choose _ value _ _ _ _ _ test tested _ chosen =>
    rw [compile,choose]
    refine Flow.Runs.bind_iff.mpr ⟨_,_,atom.mpr tested,Flow.Runs.bind_iff.mpr ⟨_,_,?_,.done⟩⟩
    cases eq : value.truth <;> rw [eq] at chosen <;> exact chosen
  | @loop h _ _ _ fn name stmt _ _ start _ visits body =>
    rw [compile]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,atom.mpr start,
      loops_run (g := ⟨name,h.test,h.next,stmt⟩) (fn := fn) body visits⟩
  | @after fn stmt test _ _ _ _ _ visits body =>
    rw [compile]
    exact loops_run (g := ⟨none,some test,none,stmt⟩) (fn := fn) body visits

end JsProof.JSCert.Registered.AsiMachine
