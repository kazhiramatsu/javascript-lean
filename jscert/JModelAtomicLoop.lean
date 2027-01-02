import JModelAtomicTrial

/-!
Expand the helper repetitions into a flat sequence, including the seven
factories chosen by the exclusion filter. Every trial runs with the log
of the preceding one. At each cut the external payload is unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AtomicGate
open Test262 Test262.AtomicAccess
open AsyncMachine (Ends)
variable {A S : Type} {s t : World S} {seed : Index S} {k : Tail S A}
  {op : AtomicAccess.Op} {xs : List Trial}

def repeatTrials : List (Option Factory) → List Trial → List Trial
  | [],_ => []
  | _::fs,qs => qs ++ repeatTrials fs qs

def schedule (r : Roster) := repeatTrials r.factories r.trials

theorem length (fs : List (Option Factory)) (qs : List Trial) :
    (repeatTrials fs qs).length = fs.length * qs.length := by
  induction fs with
  | nil => rw [repeatTrials,List.length_nil,List.length_nil,Nat.zero_mul]
  | cons f fs ih =>
    rw [repeatTrials,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem repeats (fs : List (Option Factory)) (qs : List Trial) (ok : Trial → Bool) :
    (repeatTrials fs qs).all ok = (if fs.isEmpty then true else qs.all ok) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [repeatTrials,List.all_append,ih]
    cases fs <;> cases eq : qs.all ok <;> rfl

theorem all (r : Roster) (ok : Trial → Bool) :
    (schedule r).all ok = r.trials.all ok := by
  rw [schedule,repeats]
  have used : r.factories.isEmpty = false := by cases r <;> rfl
  rw [used]
  rfl

def loop (op : AtomicAccess.Op) (seed : Index S) (k : Tail S A) :=
  Flow.Series.compile (assertion op seed k)

theorem loop_iff :
    Ends (loop op seed k xs) s () t ↔
      xs.all (fun q => q.allowed op) = true ∧ recordHooks (xs.flatMap Trial.hooks) s = t := by
  induction xs generalizing s with
  | nil =>
    rw [AsyncMachine.relation,loop,Flow.Series.empty,List.flatMap_nil,recordHooks,List.append_nil]
    exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | cons q qs ih =>
    rw [AsyncMachine.relation,loop,Flow.Series.cons,List.flatMap_cons,
      List.all_cons,Bool.and_eq_true,allowed_iff]
    constructor
    · rintro ⟨u,start,rest⟩
      obtain ⟨ok,rfl⟩ := assertion_iff.mp (AsyncMachine.relation.mpr start)
      obtain ⟨more,rfl⟩ := ih.mp (AsyncMachine.relation.mpr rest)
      exact ⟨⟨ok,more⟩,by simp only [recordHooks,List.append_assoc]⟩
    · rintro ⟨⟨ok,more⟩,rfl⟩
      refine ⟨_,AsyncMachine.relation.mp (assertion_iff.mpr ⟨ok,rfl⟩),
        AsyncMachine.relation.mp (ih.mpr ⟨more,?_⟩)⟩
      simp only [recordHooks,List.append_assoc]

theorem cut {left right : List Trial} (ok : Ends (loop op seed k (left ++ right)) s () t) :
    let mid := recordHooks (left.flatMap Trial.hooks) s
    Ends (loop op seed k left) s () mid ∧ mid.2 = s.2 ∧
      Ends (loop op seed k right) mid () t ∧ t.2 = s.2 := by
  obtain ⟨u,first,second⟩ := Flow.Series.append.mp (AsyncMachine.relation.mp ok)
  obtain ⟨_,rfl⟩ := loop_iff.mp (AsyncMachine.relation.mpr first)
  obtain ⟨_,rfl⟩ := loop_iff.mp (AsyncMachine.relation.mpr second)
  exact ⟨AsyncMachine.relation.mpr first,rfl,AsyncMachine.relation.mpr second,rfl⟩

end JsProof.JSCert.Registered.AtomicGate
