import FlowClassStringPatternRow

/-! The fuel is the number of remaining entries, never the length of
    a result array. A successful iteration revisits the regexp and
    rechecks the expected length after the last match. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternValues.ValueFlow
open Objects
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPattern (Pattern)
open StringPattern.PatternFlow (call_exact request request_iff)
open RegExpMatch.AccessFlow (load load_effect reads)
open RegExpArray (guardAt)

def visit (f : Frame) (a : Table) (p : Pattern) : Nat → Nat → Code Unit
  | 0,i => (lengthCheck a).bind fun _ => expectTrue (!guardAt i a.size)
  | n+1,i => (lengthCheck a).bind fun _ =>
    (expectTrue (guardAt i a.size)).bind fun _ =>
      (row f i (indexRow p)).bind fun _ => visit f a p n (i+1)

theorem visit_iff {a : Table} {f p n i h t} (bound : i+n = a.size) :
    Flow.Runs machine (visit f a p n i) h () t ↔ Iterated f a p i h t := by
  induction n generalizing i h with
  | zero =>
    have eq : i = a.size := bound
    subst i
    rw [visit,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,u,check,done⟩
      obtain ⟨read,rfl⟩ := length_iff.mp check
      obtain ⟨last,rfl⟩ := (Confirms.test ..).run.mp done
      rw [Bool.not_eq_true'] at last
      exact .done read last
    intro ran
    cases ran with
    | done read last =>
      exact ⟨(),_,length_iff.mpr ⟨read,rfl⟩,(Confirms.test ..).run.mpr ⟨by rw [last]; rfl,rfl⟩⟩
    | step less => exact False.elim (Nat.lt_irrefl _ less)
  | succ n ih =>
    have less : i < a.size := by
      rw [← bound,Nat.add_succ]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have next : i+1+n = a.size := by rw [Nat.succ_add,← Nat.add_succ]; exact bound
    rw [visit,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,u,check,more⟩
      obtain ⟨read,rfl⟩ := length_iff.mp check
      obtain ⟨_,v,test,rest⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp test
      obtain ⟨_,w,entry,tail⟩ := Flow.Runs.bind_iff.mp rest
      exact .step less read yes (row_iff.mp entry) ((ih next).mp tail)
    intro run
    cases run with
    | done => exact False.elim (Nat.lt_irrefl _ less)
    | step _ read yes entry tail =>
      exact ⟨(),_,length_iff.mpr ⟨read,rfl⟩,.bind ((Confirms.test ..).run.mpr ⟨yes,rfl⟩)
        (.bind (row_iff.mpr entry) ((ih next).mpr tail))⟩

theorem loop_exact {a : Table} {f p n i h t} (bound : i+n = a.size) :
    loop f a p n i h = some t ↔ Iterated f a p i h t := by
  refine ⟨iterated bound,?_⟩
  intro ran
  induction ran generalizing n with
  | done read last =>
    have eq : n = 0 := Nat.add_left_cancel bound
    subst n
    rw [loop,decide_eq_true (show length a _ from read_exact.mpr read),last]
    rfl
  | @step i h u t less read yes entry _ ih =>
    cases n with
    | zero => exact False.elim (Nat.ne_of_lt less bound)
    | succ n =>
      rw [loop,decide_eq_true (show length a _ from read_exact.mpr read),yes]
      change (compare f i h (indexRow p)).bind _ = _
      rw [compare_exact.mpr entry]
      exact ih (by rw [Nat.succ_add,← Nat.add_succ]; exact bound)

end JsProof.Test262.StringPatternValues.ValueFlow
