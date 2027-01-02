import FlowClassRecompileTableWrite

/-! Transfer an arbitrary successful or abrupt derivation with no assumption
    that pattern and receiver differ. The conversion port may itself write. -/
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

theorem Same.params (eq : Same m n) (keep : Respects r)
    {i p f a t} (call : Parameters r m i p f (a,t)) :
    ∃ u, Parameters r n i p f (a,u) ∧ Same t u := by
  cases call with
  | clone hit empty finish =>
    obtain ⟨u,last,next⟩ := eq.finish finish
    exact ⟨u,.clone ((eq.pattern _).symm.trans hit) empty last,next⟩
  | denied hit other => exact ⟨n,.denied ((eq.pattern _).symm.trans hit) other,eq⟩
  | convert hit chain =>
    obtain ⟨u,done,next⟩ := eq.follow keep
      (step := fun s h => Follows (RegExpRecompile.input r h f)
        (fun flags t => Finished r t i s flags))
      (fun {_ _ s _ _} first => first.follow keep
        (step := fun flags t => Finished r t i s flags) (fun last => last.finish)) chain
    exact ⟨u,.convert ((eq.pattern _).symm.trans hit) done,next⟩

theorem Same.compiled (eq : Same m n) (keep : Respects r)
    {recv p f a t} (call : Compiled r m recv p f (a,t)) :
    ∃ u, Compiled r n recv p f (a,u) ∧ Same t u := by
  cases call with
  | missing absent => exact ⟨n,.missing ((eq.brand _).symm.trans absent),eq⟩
  | branded hit detail =>
    obtain ⟨u,last,next⟩ := eq.params keep detail
    exact ⟨u,.branded ((eq.brand _).symm.trans hit) last,next⟩

theorem Same.resume (eq : Same m n) (ok : Models port r) (keep : Respects r)
    {recv p f a t} (ran : Trace port r recv p f m a t) :
    ∃ u, Trace port r recv p f n a u ∧ Same t u := by
  obtain ⟨u,hit,last⟩ := eq.compiled keep ((trace_iff ok).mp ran)
  exact ⟨u,(trace_iff ok).mpr hit,last⟩

end JsProof.Flow.Recompile
