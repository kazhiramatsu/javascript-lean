import FlowClassCollectorAppend

/-! Re-read the updated log length before comparing its Number value with the loop bound. The certificate states agreement with natural comparison, whereas the checker enforces safe inputs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

def allowed (bounded : Bool) (m n : Nat) : Bool :=
  if bounded then decide (m ≤ 2^53 ∧ n ≤ 2^53)
  else decide ((Number.ofNat m).lt (.ofNat n) = decide (m < n))

def guardPlan (bounded : Bool) (l : Log) : Option Nat → Code (Action Exit)
  | none => .done .again
  | some n => .read fun h =>
    (sample l.id lengthKey (.number (.ofNat (cursor h)))).bind fun _ =>
      if allowed bounded (cursor h) n then
        .done (choose ((Number.ofNat (cursor h)).lt (.ofNat n)))
      else .blocked "post-test numeric comparison"

theorem guard_effect (l b h) : effect (guardPlan true l b) h =
    (condition l h b).map (fun a => (a,h)) := by
  cases b with
  | none => rfl
  | some n =>
    rw [guardPlan,effect,(sample_effect ..).thenDo,condition]
    cases RegExpExecArguments.read h l.id lengthKey (.number (.ofNat (cursor h))) with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,Bool.true_and,allowed,ite_eq_left rfl]
      cases decide (cursor h ≤ 2^53 ∧ n ≤ 2^53) <;> rfl

theorem guard_iff : Runs machine (guardPlan false l b) h a t ↔ Tested l h b a ∧ t = h := by
  cases b with
  | none => exact ⟨fun hit => by cases hit; exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by rw [same]; cases eq; exact .done⟩
  | some n =>
    rw [guardPlan,Runs.read_iff,Runs.bind_iff]
    constructor
    · rintro ⟨_,v,look,cont⟩
      obtain ⟨found,same⟩ := (sample_effect ..).run.mp look
      subst v
      by_cases yes : (Number.ofNat (cursor h)).lt (.ofNat n) = decide (cursor h < n)
      · rw [allowed,ite_eq_right Bool.false_ne_true,decide_eq_true yes,ite_eq_left rfl,yes] at cont
        cases cont
        exact ⟨⟨saw_iff.mp found,yes,rfl⟩,rfl⟩
      rw [allowed,ite_eq_right Bool.false_ne_true,decide_eq_false yes,
        ite_eq_right Bool.false_ne_true] at cont
      cases cont
    rintro ⟨⟨seen,eq,rfl⟩,same⟩
    subst t
    refine ⟨(),h,(sample_effect ..).run.mpr ⟨saw_iff.mpr seen,rfl⟩,?_⟩
    rw [allowed,ite_eq_right Bool.false_ne_true,decide_eq_true eq,ite_eq_left rfl,eq]
    exact .done

end JsProof.Test262.RegExpCollect.CollectionFlow
