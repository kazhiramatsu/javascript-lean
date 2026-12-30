import ObjectTemporalEraValidationResolution

/-!
An accepted date has a resolved year and a real calendar month.
The three outcomes are pairwise disjoint. Failure to find date data
does not establish either kind of exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.EraValidation
open Values (Number Text)
open Civil MonthReference

structure Accepted (q : Request) (x : Payload) : Prop where
  ready : missing q = false
  record : ∃ v, Resolved q.prepared q.system q.kind v ∧ Stored q v x
  valid : x.valid
  family : x.family = q.family

variable {q : Request} {x : Payload}

theorem accepted (ok : evaluate q = some x) : Accepted q x := by
  unfold evaluate at ok
  obtain ⟨v,hit,ok⟩ := unpack ok
  obtain ⟨a,out,ok⟩ := unpack ok
  change (guard (f:=Option) ((a.valid && decide (a.family = q.family)) = true) >>=
    fun _ => some a) = some x at ok
  unfold guard at ok
  split at ok
  · rename_i valid
    cases ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨enough,source⟩ := Civil.created hit
    exact ⟨enough,⟨v,source,stored out⟩,valid.1,valid.2⟩
  · cases ok

theorem disjoint (miss : MissingPair q) (bad : Unknown q) : False :=
  Bool.false_ne_true (bad.1.symm.trans miss.2.2.2)

theorem invalid (bad : Unknown q) (ok : Accepted q x) : False := by
  obtain ⟨v,h,_⟩ := ok.record
  have year := h.year
  rw [cannot_resolve bad] at year
  cases year

theorem pair_required (miss : MissingPair q) (ok : Accepted q x) : False :=
  Bool.false_ne_true (ok.ready.symm.trans miss.2.2.2)

end JsProof.Objects.Temporal.EraValidation
