import FlowClassCollectorSlots

/-! The source bound used for the assertions follows from the successful expected-array literal, independently of the exec loop budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Flow.PostSchedule (schedule)
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair guardAt)
open RegExpExecArguments (read Saw)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

def assertLog (pair : Pair) (n : Nat) : Code Unit :=
  (compareAt pair lengthKey).bind fun _ => visit pair n 0 n

theorem assert_effect (h pair) (safe : n ≤ 2^53) :
    Confirms h (assertLog pair n) (inspect h pair n) := by
  rw [assertLog,inspect,decide_eq_true safe,Bool.true_and,Bool.and_assoc]
  exact (compare_effect ..).conj (visit_effect safe (Nat.zero_add n))

theorem visited {size : Nat} (bound : i+n = size) (ok : Iterated h pair size i) :
    read h pair.actual lengthKey (.number (.ofNat size)) = true ∧
    RegExpArray.loop h pair i n = true := by
  induction n generalizing i with
  | zero =>
    cases ok with
    | done len _ | step len _ _ _ => exact ⟨saw_iff.mpr len,rfl⟩
  | succ n ih =>
    have lt : i < size := by rw [←bound,Nat.add_succ]; exact Nat.lt_succ_of_le (Nat.le_add_right ..)
    have next : i+1+n = size := by rw [Nat.succ_add,←Nat.add_succ];exact bound
    cases ok with
    | done => exact False.elim (Nat.lt_irrefl _ lt)
    | step len _ pair tail =>
      rw [RegExpArray.loop,compared_iff.mpr pair]
      exact ⟨saw_iff.mpr len,(ih next tail).2⟩

theorem assert_iff (safe : n ≤ 2^53) :
    Runs machine (assertLog pair n) h () t ↔ Observed h pair n ∧ t = h := by
  rw [(assert_effect _ _ safe).run]
  refine ⟨fun ⟨ok,eq⟩ => ⟨observed ok,eq⟩,?_⟩
  rintro ⟨⟨length,visit⟩,same⟩
  obtain ⟨size,values⟩ := visited (Nat.zero_add n) visit
  rw [inspect,compared_iff.mpr length,size,decide_eq_true safe,values]
  exact ⟨rfl,same⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
