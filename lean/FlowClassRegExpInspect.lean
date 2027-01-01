import FlowClassRegExpCompare

/-! The old checker computes the invariant loop bound once. In the
    converse direction recover this bound and the complete list of indexed
    comparisons from Iterated, including its empty execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpArray.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (path path_effect resolves load load_effect assign assign_effect assigned)
open RegExpCursor.CursorFlow (ArrayResult prepare prepare_effect prepared request request_effect
  request_iff origin)
open RegExpCursor (Context)
open RegExpUnit (indexKey inputKey)

open RegExpExecArguments (Saw)

def loopAt (p : Pair) (i : Nat) : Nat → Code Unit
  | 0 => .done ()
  | n+1 => (compareAt p (Assign.indexKey i)).bind fun _ => loopAt p (i+1) n

theorem loop_effect (p i n h) : Confirms h (loopAt p i n) (loop h p i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact (compare_effect p _ h).conj (ih (i+1))

def observations (p : Pair) (n : Nat) (brand : Option Bool) : Code Unit :=
  let bound := (instancePlan p brand).bind fun _ => expectTrue (decide (n ≤ Arrays.maxLength))
  let lengths := (compareAt p Assign.lengthKey).bind fun _ =>
    sample p.expected Assign.lengthKey (.number (.ofNat n))
  let fields := (compareAt p indexKey).bind fun _ => compareAt p inputKey
  (((bound.bind fun _ => lengths).bind fun _ => fields).bind fun _ => loopAt p 0 n)

theorem observations_effect (p n b h) :
    Confirms h (observations p n b) (inspect h p n b) :=
  ((((instance_effect p b h).conj (Confirms.test _ _)).conj
      ((compare_effect p _ h).conj (sample_effect _ _ _ h))).conj
    ((compare_effect p _ h).conj (compare_effect p _ h))).conj (loop_effect p 0 n h)

theorem loop_checked {h p n i} (ran : Iterated h p n i) :
    Saw h p.expected Assign.lengthKey (.number (.ofNat n)) ∧
    ∃ k, i+k = n ∧ loop h p i k = true := by
  induction ran with
  | done size _ => exact ⟨size,0,rfl,rfl⟩
  | step size _ matchesAt _ ih =>
    obtain ⟨k,eq,ok⟩ := ih.2
    rw [Nat.succ_add] at eq
    exact ⟨size,k+1,eq,Bool.and_eq_true_iff.mpr ⟨compared_iff.mpr matchesAt,ok⟩⟩

theorem observed_iff {h p n b} (result : ArrayResult h p.actual) (small : n ≤ Arrays.maxLength) :
    inspect h p n b = true ↔ Observed h p n b := by
  refine ⟨observed,?_⟩
  intro witness
  obtain ⟨size,k,eq,ok⟩ := loop_checked witness.elements
  rw [Nat.zero_add] at eq
  subst k
  rw [inspect,(instance_iff result).mpr witness.array,decide_eq_true small,
    compared_iff.mpr witness.length,saw_iff.mpr size,compared_iff.mpr witness.index,
    compared_iff.mpr witness.input,ok]
  rfl

def validateAt (i : ObjectId) (x : Expected) : Code Unit :=
  (expected x).bind fun a => observations ⟨i,a⟩ x.entries.length x.brand

theorem validate_effect (i x h) :
    effect (validateAt i x) h = (validate h i x).map receipt := by
  rw [validateAt,validate]
  apply Flow.Linear.Gate.value (expected_effect x h)
  intro a t
  exact (observations_effect _ _ _ t).again

theorem validated_iff {i x h w} (actual : ArrayResult h i) :
    Runs machine (validateAt i x) h () w ↔ Validated h i x w := by
  rw [validateAt,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,t,left,right⟩
    have made := expected_iff.mp left
    obtain ⟨_,small,hit⟩ := separate actual made
    obtain ⟨ok,rfl⟩ := (observations_effect _ _ _ t).run.mp right
    exact ⟨a,made,(observed_iff hit small).mp ok⟩
  · rintro ⟨a,made,ok⟩
    obtain ⟨_,small,hit⟩ := separate actual made
    exact ⟨a,w,expected_iff.mpr made,(observations_effect _ _ _ w).run.mpr
      ⟨(observed_iff hit small).mpr ok,rfl⟩⟩

end JsProof.Test262.RegExpArray.ArrayFlow
