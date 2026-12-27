import Test262ForOfGenerator

/-!
A productive pull consumes one literal yield. The executable fuel
bound follows from that measure alone. Reachability from a fresh
generator is equivalent to a successful run with the computed budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
variable {S : Type} {body : Body S} {s t : Client S} {v w : Scalar}
  {labels : List String}

theorem decrease
    (step : (generator body).step labels v s = .more w t) :
    ∃ x, s.generator.code.values = x :: t.generator.code.values := by
  cases s with
  | mk g localState =>
    cases pull : g.pull with
    | mk result h =>
      have got : (generator body).pull ⟨g,localState⟩ = (result,⟨h,localState⟩) := by
        change (g.pull.1,Client.mk g.pull.2 localState) = _
        rw [pull]
      cases result with
      | done => cases (no_close_done labels v got).symm.trans step
      | failed e => cases (no_close_failure labels v got).symm.trans step
      | item x =>
        have fewer := (stage_pull pull).2
        rw [generated_step body labels v localState pull,Engine.after] at step
        split at step
        · cases step
          exact ⟨x,fewer⟩
        · cases step

theorem total (body : Body S) (s : Client S) (v labels) :
    ∃ r, pump (generator body) labels (s.generator.code.values.length+1) v s = some r := by
  generalize eq : s.generator.code.values = xs
  induction xs generalizing s v with
  | nil =>
    rw [List.length,pump]
    cases h : (generator body).step labels v s with
    | halt r => exact ⟨r,rfl⟩
    | more w t =>
      obtain ⟨x,bad⟩ := decrease h
      cases eq.symm.trans bad
  | cons x xs ih =>
    rw [List.length,pump]
    cases h : (generator body).step labels v s with
    | halt r => exact ⟨r,rfl⟩
    | more w t =>
      obtain ⟨y,less⟩ := decrease h
      exact ih t w (List.cons.inj (less.symm.trans eq)).2

def run (body : Body S) (code : Source) (initial : S) : Option (Final (Client S)) :=
  pump (generator body) [] (code.values.length+1) .undef ⟨.start code,initial⟩

theorem finishes (body : Body S) (code : Source) (initial : S) :
    ∃ r, run body code initial = some r :=
  total body ⟨.start code,initial⟩ .undef []

theorem run_iff {code initial r} :
    run body code initial = some r ↔ ∃ n, Execution (generator body) []
      n .undef ⟨.start code,initial⟩ r := by
  constructor
  · intro h
    obtain ⟨n,_,proof⟩ := sound h
    exact ⟨n,proof⟩
  · rintro ⟨n,proof⟩
    obtain ⟨answer,computed⟩ := finishes body code initial
    obtain ⟨_,_,history⟩ := sound computed
    rw [(proof.unique history).2]
    exact computed

end JsProof.Test262.ForOf
