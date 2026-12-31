import Test262SmTypedFixedCreate

/-!
Link source-level boolean assertions and normal or caught completions to the exact same post-mutation object. Each fresh error is threaded into the next loop iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFixed
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)

open GeneratorMeta (repack unpack)
open Objects.DataViews (Bytes)

def Check.agrees (q : Check) (m : Mutation) (n : Nat) :=
  decide (q.caught = fails n m) &&
    HarnessSelf.equal (flag false) (flag q.extensible) &&
    HarnessSelf.equal (flag (decide (n = 0))) (flag q.sealed) &&
    HarnessSelf.equal (flag (decide (n = 0))) (flag q.frozen)

structure Observed (q : Check) (m : Mutation) (n : Nat) : Prop where
  caught : q.caught = fails n m
  extensible : q.extensible = false
  sealed : q.sealed = decide (n = 0)
  frozen : q.frozen = decide (n = 0)

theorem flag_match {x y : Bool} : HarnessSelf.equal (flag x) (flag y) = true ↔ y = x := by
  rw [HarnessSelf.same_iff]
  constructor
  · intro h
    cases x <;> cases y <;> first | rfl | cases h
  · rintro rfl;rfl

theorem agrees_iff {q m n} : Check.agrees q m n = true ↔ Observed q m n := by
  rw [Check.agrees,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    flag_match,flag_match,flag_match]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨⟨⟨h.caught,h.extensible⟩,h.sealed⟩,h.frozen⟩⟩

def pass (d : Bool) (m : Mutation) (q : Check) (n : Nat) :=
  startOK d n && q.agrees m (visible d n)

def effect (q : Check) (h : World) := if q.caught then next .typeError h else h

structure Attempt (d : Bool) (m : Mutation) (q : Check) (n : Nat) (h t : World) : Prop where
  built : Created d n
  action : ∀ little bytes p, Final (snap d n little bytes) backing m (allocated p) (changed p)
  outcome : Observed q m (visible d n)
  handled : if q.caught then Checked .typeError h t else t = h

theorem Attempt.steps {d m q n h t} (a : Attempt d m q n h t) (little : Bool) (bytes : Bytes) (p) :
    let o := ops (S:=Unit) (snap d n little bytes) backing
    Mutation.run o (allocated p) targetId m =
      some ((if q.caught then .typeError else .normal (.object targetId)),changed p) ∧
    o.extensible (changed p) targetId = some (.normal q.extensible,changed p) ∧
    Integrity.run o (changed p) targetId (.check .sealed) =
      some (.normal q.sealed,changed p) ∧
    Integrity.run o (changed p) targetId (.check .frozen) =
      some (.normal q.frozen,changed p) := by
  have run := a.action little bytes p
  dsimp only
  rw [a.outcome.caught,a.outcome.extensible,a.outcome.sealed,a.outcome.frozen,
    ← a.built.length little bytes]
  exact ⟨run.run,run.stopped,run.test _,run.test _⟩

theorem effect_ready (q : Check) (r : Ready h) : Ready (effect q h) := by
  unfold effect;split
  · exact r.after .typeError
  · exact r

theorem attempt_iff {d m q n h} (r : Ready h) :
    pass d m q n = true ↔ Attempt d m q n h (effect q h) := by
  rw [pass,Bool.and_eq_true,start_iff,agrees_iff]
  constructor
  · rintro ⟨ok,obs⟩
    refine ⟨ok,fun l a p => (changed_exact ok _ l a p _).mpr rfl,obs,?_⟩
    unfold effect;split
    · exact r.checked _
    · rfl
  · exact fun x => ⟨x.built,x.outcome⟩

theorem Attempt.after {d m q n h t} (a : Attempt d m q n h t) : t = effect q h := by
  have ok := a.handled
  unfold effect
  by_cases c : q.caught = true
  · rw [ite_eq_left c] at ok ⊢;exact ok.exactHeap
  · rw [ite_eq_right c] at ok ⊢;exact ok

theorem visits_iff {xs : List Nat} {d m q h} (ready : Ready h) :
    xs.all (pass d m q) = true ↔ ∃ t, Visits (Attempt d m q) xs h t ∧ Ready t := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.done,ready⟩,fun _ => rfl⟩
  | cons n xs ih =>
    rw [List.all_cons,Bool.and_eq_true,attempt_iff ready]
    constructor
    · rintro ⟨head,tail⟩
      obtain ⟨t,steps,good⟩ := (ih (effect_ready q ready)).mp tail
      exact ⟨t,.more head steps,good⟩
    · rintro ⟨t,steps,good⟩
      cases steps with
      | more first rest =>
        rw [first.after] at rest first
        exact ⟨first,(ih (effect_ready q ready)).mpr ⟨t,rest,good⟩⟩

end JsProof.Test262.SmTypedFixed
