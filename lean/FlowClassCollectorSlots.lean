import FlowClassCollectorSeries

/-! The checking loop evaluates the left length on each guard, including the final false test, and then compares the two indexed reads in source order. -/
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

def visit (pair : Pair) (size : Nat) : Nat → Nat → Code Unit
  | i,0 =>
    (sample pair.actual lengthKey (.number (.ofNat size))).bind fun _ =>
      expectTrue (!guardAt i size)
  | i,n+1 =>
    (sample pair.actual lengthKey (.number (.ofNat size))).bind fun _ =>
      (expectTrue (guardAt i size)).bind fun _ =>
      (compareAt pair (indexKey i)).bind fun _ => visit pair size (i+1) n

theorem visit_effect {size : Nat} (safe : size ≤ 2^53) (bound : i+n = size) :
    Confirms h (visit pair size i n)
      (read h pair.actual lengthKey (.number (.ofNat size)) && RegExpArray.loop h pair i n) := by
  induction n generalizing i with
  | zero =>
    have same : i = size := bound
    subst i
    rw [visit,RegExpArray.loop,guardAt,Number.natural_lt safe safe,decide_eq_false (Nat.lt_irrefl _)]
    exact (sample_effect ..).conj (Confirms.test ..)
  | succ n ih =>
    have lt : i < size := by rw [←bound,Nat.add_succ]; exact Nat.lt_succ_of_le (Nat.le_add_right ..)
    have next : i+1+n = size := by rw [Nat.succ_add,←Nat.add_succ];exact bound
    have yes : guardAt i size = true := by
      rw [guardAt,Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) safe) safe,decide_eq_true lt]
    rw [visit,RegExpArray.loop,yes]
    have done := (sample_effect pair.actual lengthKey (.number (.ofNat size)) h).conj
      ((Confirms.test h true).conj ((compare_effect pair (indexKey i) h).conj (ih next)))
    rw [Bool.true_and] at done
    cases hit : read h pair.actual lengthKey (.number (.ofNat size)) <;> rw [hit] at done <;>
      exact done

end JsProof.Test262.RegExpCollect.CollectionFlow
