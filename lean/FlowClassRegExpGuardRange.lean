import FlowClassRegExpAccess
import Test262RegExpGuard

/-! Short-circuit the null guard before any indexed access. A passing
    guard leaves the heap unchanged and suppresses every failure body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGuard.GuardFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open RegExpCore (AnswerId)
open RegExpMatch.AccessFlow (load load_effect)

def entry (a : AnswerId) (i : Nat) (s : Text) : Code Unit :=
  match a with
  | none => .blocked "null guard entered its failure branch"
  | some id =>
    (load id (Assign.indexKey i)).bind fun
      | .primitive d => expectTrue (Harness.strict d (.text s))
      | _ => .blocked "expected a primitive result entry"

theorem entry_effect (a i s h) : Confirms h (entry a i s) (skip h a i s) := by
  cases a with
  | none => rfl
  | some id =>
    rw [Confirms,entry,sequence,load_effect,skip,condition,either,mismatch]
    cases eq : StringMutation.read h id (Assign.indexKey i) with
    | none => rfl
    | some result =>
      rcases result with ⟨(d|_|_),u⟩ <;> try rfl
      cases RegExpExecReuse.preserved eq
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      have verdict (b : Bool) : Confirms h (expectTrue b) (decide (some (!b) = some false)) := by
        cases b <;> rfl
      exact verdict _

theorem entry_iff {a i s h t} :
    Runs machine (entry a i s) h () t ↔ Skipped h a i s ∧ t = h := by
  rw [(entry_effect _ _ _ _).run]
  exact ⟨fun ⟨seen,eq⟩ => ⟨skipped seen,eq⟩,
    fun ⟨ok,eq⟩ => ⟨decide_eq_true ok.same,eq⟩⟩

def visit (a : AnswerId) (s : Text) (stop i : Nat) : Nat → Code Unit
  | 0 => expectTrue (!within i stop)
  | n+1 =>
    (expectTrue (within i stop)).bind fun _ =>
    (entry a i s).bind fun _ => visit a s stop (i+1) n

theorem visit_iff {h a s stop i n t} (safe : stop+1 ≤ 2^53)
    (size : i+n = stop+1) :
    Runs machine (visit a s stop i n) h () t ↔ Visited h a s stop i ∧ t = h := by
  have small : stop ≤ 2^53 := Nat.le_trans (Nat.le_succ _) safe
  induction n generalizing i with
  | zero =>
    have endAt : i = stop+1 := size
    cases endAt
    have failed : within (stop+1) stop = false :=
      (Number.natural_le safe small).trans (decide_eq_false (Nat.not_succ_le_self _))
    rw [visit,failed,(Confirms.test _ _).run]
    exact ⟨fun ⟨_,eq⟩ => ⟨.done failed,eq⟩,fun ⟨_,eq⟩ => ⟨rfl,eq⟩⟩
  | succ n ih =>
    have count : i+n = stop := Nat.succ.inj size
    have valid : i ≤ stop := Nat.le_trans (Nat.le_add_right i n) (Nat.le_of_eq count)
    have active : within i stop = true :=
      (Number.natural_le (Nat.le_trans valid small) small).trans (decide_eq_true valid)
    have more := ih (i := i+1) (by rw [Nat.succ_add,count])
    rw [visit,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,test,rest⟩
      obtain ⟨_,rfl⟩ := (Confirms.test _ _).run.mp test
      obtain ⟨_,_,probe,tail⟩ := Runs.bind_iff.mp rest
      obtain ⟨first,rfl⟩ := entry_iff.mp probe
      obtain ⟨last,eq⟩ := more.mp tail
      exact ⟨.next active first last,eq⟩
    rintro ⟨history,eq⟩
    cases history with
    | done endTest => cases active.symm.trans endTest
    | next _ first last =>
      exact ⟨_,_,(Confirms.test _ _).run.mpr ⟨active,rfl⟩,
        .bind (entry_iff.mpr ⟨first,rfl⟩) (more.mpr ⟨last,eq⟩)⟩

end JsProof.Test262.RegExpGuard.GuardFlow
