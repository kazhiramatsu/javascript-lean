import Test262IntlDurationSplitSchedule

/-!
Each leading unit is checked separately. The finite check establishes
exact positive and negative nanosecond totals, the residual assertion,
the extra-nanosecond bound and both validity judgments. It never calls
any date, time or locale service in the host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open IntlDurationTime (Period periods)

private theorem advance {k ks} (this : (rows k ks).all check = true)
    (more : (schedule ks).all check = true) :
    (schedule (k::ks)).all check = true := by
  rw [schedule,List.all_append,this,more]
  rfl

theorem complete : ∀ q ∈ schedule periods, Score q := by
  apply scored
  unfold periods
  repeat' (refine advance (by kernel_rfl) ?_)
  rfl

end JsProof.Test262.IntlDurationSplit
