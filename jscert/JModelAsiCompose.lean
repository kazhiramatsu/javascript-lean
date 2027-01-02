import JModelAsiComplete

/-!
Sequence on a shared scope without reinitializing declarations.
Observe empty completion and explicit undefined separately. An abrupt
prefix never evaluates the second statement.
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

theorem resume_after {A : Type} {k : Asi.Completion → Task A} {out : A}
    (done : Trace (compile p) s c u) :
    Flow.Runs machine ((compile p).bind k) s out t ↔ Flow.Runs machine (k c) u out t := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨d,z,first,rest⟩
    obtain ⟨rfl,rfl⟩ := Flow.Runs.deterministic (trace_iff.mp done) first
    exact rest
  · exact fun rest => ⟨_,_,trace_iff.mp done,rest⟩

theorem normal_next {d : Asi.Completion} (other : Asi.Stmt) (done : Trace (compile p) s c u)
    (normal : c.exit = .normal) :
    Trace (compile (.sequence p other)) s d t ↔
      ∃ result, Trace (compile other) u result t ∧ result.fill c.value = d := by
  rw [trace_iff,compile,sequence,resume_after done,ite_eq_right (not_not_intro normal),
    Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,last,hit,endStep⟩
    obtain ⟨eq,rfl⟩ := Flow.Runs.done_iff.mp endStep
    exact ⟨result,trace_iff.mpr hit,eq⟩
  · rintro ⟨result,hit,rfl⟩
    exact ⟨_,_,trace_iff.mp hit,.done⟩

theorem abrupt_next {d : Asi.Completion} (other : Asi.Stmt) (done : Trace (compile p) s c u)
    (stop : c.exit ≠ .normal) :
    Trace (compile (.sequence p other)) s d t ↔ c = d ∧ u = t := by
  rw [trace_iff,compile,sequence,resume_after done,ite_eq_left stop,Flow.Runs.done_iff]

theorem empty_next {other : Asi.Stmt}
    (first : Trace (compile p) s c u) (normal : c.exit = .normal)
    (last : Trace (compile other) u Asi.empty t) :
    Trace (compile (.sequence p other)) s c t := by
  apply (normal_next _ first normal).mpr
  refine ⟨_,last,?_⟩
  cases c
  cases normal
  rfl

theorem explicit_next {other : Asi.Stmt}
    (first : Trace (compile p) s c u) (normal : c.exit = .normal)
    (last : Trace (compile other) u Asi.undefined t) :
    Trace (compile (.sequence p other)) s Asi.undefined t :=
  (normal_next _ first normal).mpr ⟨_,last,Asi.explicit_undefined ..⟩

end JsProof.JSCert.Registered.AsiMachine
