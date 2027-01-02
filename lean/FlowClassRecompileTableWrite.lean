import FlowClassRecompileTable

/-! A setter sees the same heap. Both of its outgoing paths preserve the
    pointwise correspondence, including a throw after a partial update. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Recompile
open Objects
open Objects.RegExpRecompile
open Values (Text)
open OrdinaryAccess (Dispatcher Dispatches)
open Linear (machine effect sequence fetch Cell)
variable {α S : Type}
variable {port : Port α S} {r : Runtime α S}
variable {m n : Memory α S}

theorem Same.write (eq : Same m n) {i p a t}
    (first : Written r m i p (a,t)) :
    ∃ u, Written r n i p (a,u) ∧ Same t u := by
  obtain ⟨c,h,set,res⟩ := first
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj res
  rw [eq.heap] at set
  exact ⟨_,⟨c,h,set,rfl⟩,eq.install i p h⟩

theorem Same.finish (eq : Same m n) {i s f a t}
    (first : Finished r m i s f (a,t)) :
    ∃ u, Finished r n i s f (a,u) ∧ Same t u := by
  cases first with
  | invalid bad => exact ⟨n,.invalid bad,eq⟩
  | valid good set =>
    obtain ⟨u,changed,kept⟩ := eq.write set
    exact ⟨u,.valid good changed,kept⟩

theorem Same.follow (eq : Same m n) (keep : Respects r)
    {step : Text → Memory α S → Reply α S → Prop}
    (next : ∀ {m n s a t}, Same m n → step s m (a,t) → ∃ u, step s n (a,u) ∧ Same t u)
    {x a t} (call : Follows (RegExpRecompile.input r m x) step (a,t)) :
    ∃ u, Follows (RegExpRecompile.input r n x) step (a,u) ∧ Same t u := by
  cases call with
  | normal first rest =>
    obtain ⟨_,seen,kept⟩ := eq.input keep first
    obtain ⟨u,steps,last⟩ := next kept rest
    exact ⟨u,.normal seen steps,last⟩
  | error err =>
    obtain ⟨u,seen,kept⟩ := eq.input keep err
    exact ⟨u,.error seen,kept⟩
  | raised err =>
    obtain ⟨u,seen,kept⟩ := eq.input keep err
    exact ⟨u,.raised seen,kept⟩

end JsProof.Flow.Recompile
