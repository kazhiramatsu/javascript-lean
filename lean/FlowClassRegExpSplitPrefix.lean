import FlowClassRegExpSplitCopies

/-! Identify the failed capture and all data properties already installed.
    The heap at the throwing Get includes its own effects. No later
    capture is read or copied. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SplitSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff number number_iff)
open RegExpSplit (Request Cursor)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
variable {set : Dispatcher S Q R}

theorem failed (ok : Models sys m ops) {q i e k j n h error t}
    (ran : Runs sys (copy m ops q i e k j n) h (.throwValue error) t) :
    ∃ d u, d < k ∧
      Runs sys (copy m ops q i e d j n) h (.normal (RegExpSplit.resume q e (n+d))) u ∧
      Runs sys (get m ops i (Assign.indexKey (j+d))) u (.throwValue error) t := by
  induction k generalizing h n j with
  | zero => cases ran
  | succ k ih =>
    cases (copied ok).mp ran with
    | thrown thrown =>
      exact ⟨0,h,Nat.zero_lt_succ _,.done,
        (get_iff ok ..).mpr (RegExpExec.read_iff.mpr thrown)⟩
    | next read put rest =>
      obtain ⟨d,u,less,part,failed⟩ := ih ((copied ok).mpr rest)
      rw [Nat.succ_add] at part failed
      refine ⟨d+1,u,Nat.succ_lt_succ less,?_,failed⟩
      exact (copied ok).mpr (.next read put ((copied ok).mp part))

theorem copied_count (ok : Models sys m ops) {q i e k j n h result t}
    (ran : Runs sys (copy m ops q i e k j n) h (.normal result) t) :
    result = RegExpSplit.resume q e (n+k) :=
  RegExpSplit.copied_count ((copied ok).mp ran)

end JsProof.Flow.SplitSchedule
