import JModelAsyncWaitChecks

/-!
An immediate probe never registers a waiter. Keep the exact assertion
count, including the initial availability check and both destructured
fields when present. The caller's store is external to the test cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitDirect
open Test262 Test262.AtomicImmediate
open AsyncWaitChecks (Direct direct_iff)
open Flow.Linear (machine insist)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool}
  {p : AtomicImmediate.Program} {src : String} {n : Nat}

def plan (p : AtomicImmediate.Program) : Flow.Linear.Code Nat Nat :=
  insist (!p.probes.isEmpty) <|
    (Flow.Series.compile (AsyncWaitChecks.inspect p.env) p.probes).bind fun _ => .done p.total

theorem plan_iff : Flow.Runs machine (plan p) 0 n 0 ↔ AtomicImmediate.Runs strict p n := by
  rw [plan,AsyncWaitInput.guard_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨used,_,u,ran,result⟩
    obtain ⟨eq,done⟩ := Flow.Runs.done_iff.mp result
    subst u
    exact ⟨(Bool.not_eq_true' _).mp used,direct_iff.mp ran,eq.symm⟩
  · intro h
    exact ⟨(Bool.not_eq_true' _).mpr h.present,(),0,direct_iff.mpr h.checks,
      Flow.Runs.done_iff.mpr ⟨h.count.symm,rfl⟩⟩

theorem file : AtomicImmediate.Pass strict src ↔ Accepted sys s AtomicImmediate.lex
    AtomicImmediate.parse strict src (fun p => Flow.Runs machine (plan p) 0 p.total 0) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,(plan_iff (strict := strict)).mpr (h.count ▸ h)⟩
  · rintro ⟨ts,p,lex,parsed,ran⟩
    exact ⟨ts,p,p.total,lex,parsed,plan_iff.mp ran⟩

end JsProof.JSCert.Registered.AsyncWaitDirect
