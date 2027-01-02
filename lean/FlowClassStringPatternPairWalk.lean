import FlowClassStringPatternPairExec
import FlowClassStringPatternRow
import FlowClassConfirmIff

/-! Read actual and expected cells in that order. Use strict equality
    on values rather than the SameValue comparison of other profiles.
    Revisit the length on every iteration, including the exit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternPair.PairFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringPattern (initial)
open StringPatternValues.ValueFlow (load_iff read_exact lengthCheck length_iff)
open RegExpMatch.AccessFlow (load)
open RegExpArray (Pair guardAt)

def cell (p : Pair) (k : Key) : Code Unit :=
  (load p.actual k).bind fun x =>
    (load p.expected k).bind fun y => expectTrue (ArraySearch.equal .indexOf x y)

theorem compared_iff {h p k} : compare h p k = true ↔ Compared h p k := by
  refine ⟨compared,?_⟩
  rintro ⟨x,y,a,b,ok⟩
  rw [compare,read_exact.mpr a,read_exact.mpr b]
  exact ok

theorem cell_effect (p k h) : Confirms h (cell p k) (compare h p k) := by
  apply Confirms.of_runs
  intro t
  rw [cell,Flow.Runs.bind_iff,compared_iff]
  constructor
  · rintro ⟨x,u,act,tail⟩
    obtain ⟨leftRead,rfl⟩ := load_iff.mp act
    obtain ⟨y,v,want,seen⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨rightRead,rfl⟩ := load_iff.mp want
    obtain ⟨test,rfl⟩ := (Confirms.test ..).run.mp seen
    exact ⟨⟨x,y,leftRead,rightRead,test⟩,rfl⟩
  rintro ⟨⟨x,y,a,b,ok⟩,rfl⟩
  exact ⟨x,_,load_iff.mpr ⟨a,rfl⟩,.bind (load_iff.mpr ⟨b,rfl⟩)
    ((Confirms.test ..).run.mpr ⟨ok,rfl⟩)⟩

def limit (p : Pair) (n : Nat) := lengthCheck ⟨p.expected,n⟩

theorem limit_effect (p n h) : Confirms h (limit p n) (decide (lengthRead h p n)) := by
  apply Confirms.of_runs
  intro t
  rw [limit,length_iff,decide_eq_true_eq,lengthRead,read_exact]
  rfl

def visit (p : Pair) (size i : Nat) : Nat → Code Unit
  | 0 => (limit p size).bind fun _ => expectTrue (!guardAt i size)
  | n+1 =>
    let good := (limit p size).bind fun _ => expectTrue (guardAt i size)
    (good.bind fun _ => cell p (Assign.indexKey i)).bind fun _ => visit p size (i+1) n

theorem visit_effect (p size i n h) : Confirms h (visit p size i n) (loop h p size i n) := by
  induction n generalizing i with
  | zero => exact (limit_effect ..).conj (Confirms.test ..)
  | succ n ih =>
    exact (((limit_effect ..).conj (Confirms.test ..)).conj (cell_effect ..)).conj (ih _)

theorem loop_iff {h p size i n} (bound : i+n = size) :
    loop h p size i n = true ↔ Iterated h p size i := by
  refine ⟨iterated bound,?_⟩
  intro ran
  induction ran generalizing n with
  | done read stop =>
    have zero : n = 0 := Nat.add_left_cancel bound
    subst n
    rw [loop,decide_eq_true (show lengthRead h p _ from read_exact.mpr read),stop]
    rfl
  | step less read yes item _ ih =>
    cases n with
    | zero => exact False.elim (Nat.ne_of_lt less bound)
    | succ n =>
      rw [loop,decide_eq_true (show lengthRead h p _ from read_exact.mpr read),
        yes,compared_iff.mpr item]
      exact ih (by rw [Nat.succ_add,← Nat.add_succ]; exact bound)

end JsProof.Test262.StringPatternPair.PairFlow
