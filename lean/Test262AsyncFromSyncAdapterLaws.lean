import Test262AsyncFromSyncAdapter

/-!
Exact normal and abrupt projections at the sync iterator boundary.
Values are unrestricted in these rules. The distinction between an
absent argument and an explicit undefined remains observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
variable (i : Iterator) (r : Request) (arg : Option Payload) (d : Bool)
  (e v : Payload) (op : Op) (m : Method)

theorem cleanup_no_value (rec : Record) :
    cleanup (.object rec) = ([.close,.get .leave,.call ⟨.leave,none⟩],none) := rfl

theorem cleanup_once :
    (cleanup m).1 = [.close,.get .leave] ∨
    (cleanup m).1 = [.close,.get .leave,.call ⟨.leave,none⟩] := by
  cases m <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem close_keeps_throw :
    close m (some e) = ⟨(cleanup m).1,.reject e⟩ := by cases m <;> rfl

theorem missing_with_error (h : (cleanup m).2 = some e) :
    (close m none).result = .reject e := by
  change Result.reject ((cleanup m).2.getD (.fault .missingThrow)) = _
  rw [h];rfl

theorem missing_without_error (h : (cleanup m).2 = none) :
    (close m none).result = .reject (.fault .missingThrow) := by
  change Result.reject ((cleanup m).2.getD (.fault .missingThrow)) = _
  rw [h];rfl

theorem next_forward (rec : Record) (h : i.next = .object rec) :
    adapter i ⟨.next,arg⟩ =
      (continuation i ⟨.next,arg⟩ rec).prepend [.call ⟨.next,arg⟩] := by
  unfold adapter Iterator.method
  dsimp only
  rw [h]
  rfl

theorem return_forward (rec : Record) (h : i.leave = .object rec) :
    adapter i ⟨.leave,arg⟩ =
      (continuation i ⟨.leave,arg⟩ rec).prepend [.get .leave,.call ⟨.leave,arg⟩] := by
  unfold adapter Iterator.method
  dsimp only
  rw [h]
  rfl

theorem return_absent (h : i.leave = .absent ∨ i.leave = .nullish) :
    adapter i ⟨.leave,arg⟩ = ⟨[.get .leave],.item (arg.getD .undef) true⟩ := by
  unfold adapter Iterator.method
  dsimp only
  rcases h with h|h <;> rw [h] <;> rfl

theorem throw_absent (h : i.raise = .absent ∨ i.raise = .nullish) :
    adapter i ⟨.raise,arg⟩ = (close i.leave none).prepend [.get .raise] := by
  unfold adapter Iterator.method
  dsimp only
  rcases h with h|h <;> rw [h] <;> rfl

theorem done_stops :
    continuation i r (.doneThrows e) = ⟨[.readDone],.reject e⟩ := rfl

theorem value_stops :
    continuation i r (.valueThrows d e) = ⟨[.readDone,.readValue],.reject e⟩ := rfl

theorem plain_unwrap :
    unwrap i r d (.plain v) = unwrap i r d (.fulfilled v) ∧
    unwrap i r d (.fulfilled v) = ⟨[.pause (.wrapper (.item v d))],.item v d⟩ := ⟨rfl,rfl⟩

theorem rejected_queued :
    unwrap i r d (.rejected e) =
      (unwrap i r d (.poisoned e)).prepend [.pause (.wrapper (.reject e))] := rfl

theorem onFailure_exact :
    onFailure i op d e =
      ⟨if !d && op.closeOnRejection then (cleanup i.leave).1 else [],.reject e⟩ := by
  cases op <;> cases d <;> first | rfl | exact close_keeps_throw e i.leave

theorem return_no_close :
    unwrap i ⟨.leave,arg⟩ d (.rejected e) =
      ⟨[.pause (.wrapper (.reject e))],.reject e⟩ ∧
    unwrap i ⟨.leave,arg⟩ d (.poisoned e) = ⟨[],.reject e⟩ := by cases d <;> exact ⟨rfl,rfl⟩

theorem complete_no_close :
    unwrap i r true (.rejected e) =
      ⟨[.pause (.wrapper (.reject e))],.reject e⟩ ∧
    unwrap i r true (.poisoned e) = ⟨[],.reject e⟩ := ⟨rfl,rfl⟩

theorem unfinished_closes (h : op = .next ∨ op = .raise) :
    unwrap i ⟨op,arg⟩ false (.rejected e) =
      ⟨.pause (.wrapper (.reject e)) :: (cleanup i.leave).1,.reject e⟩ ∧
    unwrap i ⟨op,arg⟩ false (.poisoned e) = ⟨(cleanup i.leave).1,.reject e⟩ := by
  rcases h with rfl | rfl <;>
    exact ⟨congrArg (Step.prepend [.pause (.wrapper (.reject e))])
      (close_keeps_throw e i.leave),close_keeps_throw e i.leave⟩

end JsProof.Test262.AsyncFromSync
